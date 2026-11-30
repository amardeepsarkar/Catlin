import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.FourierSobolev.KN.ChartSobolev
import Catlin.Standard.FourierSobolev.KN.BoundaryCoords
import Catlin.Standard.FourierSobolev.KN.TangentialBesselOp
import Catlin.Standard.FourierSobolev.KN.CommutatorSymbol
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.Calculus.ChangeOfVariables
import Catlin.Standard.Calculus.IntegrabilityBracket

/-!
# Catlin.Standard.FourierSobolev.KN.CommutatorQ1

Metric `L²(Ω, dV_g)` formal adjoint `tanBesselMetricAdjoint` of `locFormTanBessel`, and the
half-step (`r_prev ≤ r ≤ r_prev + ε / 2`, `0 < ε ≤ 1`) `Q₁` tangential Bessel commutator
estimate using `BoundaryCoords` (`S1ᴴ * S1 + S2ᴴ * S2 = 1`) and `CommutatorSymbol`
(`pf-p10-kn-commutatorQ1`).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology

namespace Catlin.Standard.FourierSobolev.KN.CommutatorQ1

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
    (hK_sub : K ⊆ sys.Uc) {v : PQForm n p q} (hv : C83.W9.MemL2Form S v)
    (hv_van : ∀ z ∈ S.Ω, z ∉ K → v z = 0) :
    ∃ k0 : ℝ, 0 < k0 ∧
      (∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), k0 ≤ sys.tildeKappa y) ∧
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
  refine ⟨k0, hk0_pos, hk0, fun I J => ?_, hsum_int_H⟩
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

section MetricAdjoint

/-- Metric `L²(dV_g)` formal adjoint of `locFormTanBessel S sys r δ m χ` on `sys.Uc`:
conjugates `locFormTanBessel` by the chart volume density `sys.tildeKappa` so that
`S.l2Inner (T u) w = S.l2Inner u (T^* w)`. -/
noncomputable def tanBesselMetricAdjoint {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (r δ : ℝ) (m : ℕ) (χ : Cn n → ℝ)
    (u : PQForm n p q) : PQForm n p q :=
  open Classical in
  let v : PQForm n p q := fun z =>
    if z ∈ sys.Uc then
      ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • u z
    else 0
  sys.ofCoeff (PQForm.ofCoeff fun I J z =>
    if z ∈ sys.Uc then
      (χ z / sys.tildeKappa (sys.Ψ z) : ℂ) *
        TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v I J) (sys.Ψ z)
    else 0)

theorem tanBesselMetricAdjoint_mem_dpq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (hu_bc : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (u z)) :
    tanBesselMetricAdjoint S sys r δ m χ u ∈ C83.W9.DpqW9 S U p q := by
  classical
  obtain ⟨ψ, hψ_cd, hψ_cs, hψ_sub, _, Vψ, _, hVψ_sub, hψ_eq1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hχ_cs.isCompact hU hχ_sub
  let κ_mul : Cn n → ℝ := fun z => if z ∈ sys.Uc then ψ z * sys.tildeKappa (sys.Ψ z) else 0
  let κ_div : Cn n → ℝ := fun z => if z ∈ sys.Uc then ψ z / sys.tildeKappa (sys.Ψ z) else 0
  obtain ⟨hκm_cd, _, _, hκd_cd, _, _⟩ :=
    contDiff_tildeKappa_cutoff_helpers sys hU_sub hψ_cd hψ_cs hψ_sub
  have hψχ : ∀ z, ψ z * χ z = χ z := fun z => by
    by_cases hz : z ∈ tsupport χ
    · rw [hψ_eq1 z (hVψ_sub hz), one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hz]
  let u' : PQForm n p q := fun z => (κ_mul z : ℂ) • u z
  have hu'_sm : C83.W9.SmoothOnClosureW9 S.Ω u' := smoothOnClosureW9_smul_real S hκm_cd hu_sm
  have hu'_bc : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (u' z) := fun z hz =>
    vanishesNormalAt_smul (κ_mul z : ℂ) (hu_bc z hz)
  let φ : PQForm n p q := TangentialBesselOp.locFormTanBessel S sys r δ m χ u'
  have hφ_dpq : φ ∈ C83.W9.DpqW9 S U p q :=
    (TangentialBesselOp.tanBesselReg_bounds S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm).2.2
      hδ hu'_sm hq1 hqn hu'_bc
  have hv_eq : (fun z => (χ z : ℂ) • u' z) =
      fun z => if z ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • u z else 0 := by
    funext z
    by_cases hz : z ∈ sys.Uc
    · simp only [u', κ_mul, hz, ↓reduceIte, smul_smul]
      congr 1
      norm_cast
      rw [← mul_assoc, mul_comm (χ z) (ψ z), hψχ z, mul_comm]
    · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun hmem => hz (hU_sub (hχ_sub hmem))
      simp [hz, hχ0]
  have hadj_eq : tanBesselMetricAdjoint S sys r δ m χ u = fun z => (κ_div z : ℂ) • φ z := by
    funext z
    by_cases hz : z ∈ sys.Uc
    · have hT_z : tanBesselMetricAdjoint S sys r δ m χ u z =
          sys.ofCoeff (PQForm.ofCoeff fun I J w =>
            if w ∈ sys.Uc then
              (χ w / sys.tildeKappa (sys.Ψ w) : ℂ) *
                TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys (fun w' =>
                  if w' ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ w') * χ w' : ℝ) : ℂ) • u w' else 0)
                  I J) (sys.Ψ w)
            else 0) z := rfl
      have hφ_z : φ z =
          sys.ofCoeff (PQForm.ofCoeff fun I J w =>
            if w ∈ sys.Uc then
              (χ w : ℂ) *
                TangentialBesselOp.tanBesselL2 r δ m
                  (C83.W9.tildeCoeff sys (fun w' => (χ w' : ℂ) • u' w') I J) (sys.Ψ w)
            else 0) z := rfl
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
      rw [hκ0, Complex.ofReal_zero, zero_smul]
      have hT_z : tanBesselMetricAdjoint S sys r δ m χ u z =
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
  rw [hadj_eq]
  exact dpqW9_smul_real_cutoff hκd_cd hφ_dpq

theorem l2Inner_locFormTanBessel_eq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r ≤ (2 * m : ℝ))
    {u w : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hw : C83.W9.MemL2Form S w) :
    S.l2Inner (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) w =
      S.l2Inner u (tanBesselMetricAdjoint S sys r δ m χ w) := by
  classical
  let _ := hU
  let K : Set (Cn n) := tsupport χ
  have hK_comp : IsCompact K := hχ_cs.isCompact
  have hK_sub : K ⊆ sys.Uc := hχ_sub.trans hU_sub
  let v_u : PQForm n p q := fun z => (χ z : ℂ) • u z
  let κ_mul_χ : Cn n → ℝ := fun z => if z ∈ sys.Uc then sys.tildeKappa (sys.Ψ z) * χ z else 0
  let v_w : PQForm n p q := fun z => (κ_mul_χ z : ℂ) • w z
  have hv_u_mem : C83.W9.MemL2Form S v_u :=
    W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hχ_cd.continuous).continuousOn) hu
  have hκχ_cd : ContDiff ℝ ∞ κ_mul_χ := continuous_tildeKappa_mul_cutoff sys hU_sub hχ_cd hχ_sub
  have hv_w_mem : C83.W9.MemL2Form S v_w :=
    W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hκχ_cd.continuous).continuousOn) hw
  have hv_u_van : ∀ z ∈ S.Ω, z ∉ K → v_u z = 0 := fun z _ hzK => by
    simp [v_u, image_eq_zero_of_notMem_tsupport hzK]
  have hv_w_van : ∀ z ∈ S.Ω, z ∉ K → v_w z = 0 := fun z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    simp [v_w, κ_mul_χ, hχ0]
  have hv_w_eq : (fun z => if z ∈ sys.Uc then
      ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • w z else 0) = v_w := by
    ext z
    by_cases hz : z ∈ sys.Uc <;> simp [v_w, κ_mul_χ, hz]
  obtain ⟨_, _, _, htc_u, _⟩ := memLp_tildeCoeff_of_compact_cutoff S sys hK_comp hK_sub hv_u_mem hv_u_van
  obtain ⟨_, _, _, htc_w, _⟩ := memLp_tildeCoeff_of_compact_cutoff S sys hK_comp hK_sub hv_w_mem hv_w_van
  have htan_u : ∀ I J, MemLp (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u I J)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun I J =>
    (memLp_tanBesselL2_halfSpace r m hm hδ (htc_u I J).1).1
  have htan_w : ∀ I J, MemLp (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w I J)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun I J =>
    (memLp_tanBesselL2_halfSpace r m hm hδ (htc_w I J).1).1
  let S₀ : Set (Cn n) := S.Ω ∩ K
  have hS₀_meas : MeasurableSet S₀ := S.isOpen_Ω.measurableSet.inter hK_comp.measurableSet
  have hS₀_sub : S₀ ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hInj_Uc : Set.InjOn sys.Ψ sys.Uc := fun z₁ hz₁ z₂ hz₂ h => by
    have := congrArg sys.Ψinv h
    rwa [sys.left_inv z₁ hz₁, sys.left_inv z₂ hz₂] at this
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
  let Tu := TangentialBesselOp.locFormTanBessel S sys r δ m χ u
  let Tsw := tanBesselMetricAdjoint S sys r δ m χ w
  have hTu_van : ∀ z ∈ S.Ω, z ∉ K → Tu z = 0 := fun z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc <;> simp [hx, hχ0]
  have hTsw_van : ∀ z ∈ S.Ω, z ∉ K → Tsw z = 0 := fun z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc <;> simp [hx, hχ0]
  have hLHS_S₀ : S.l2Inner Tu w = ∫ z in S₀, S.fiberInner z (Tu z) (w z) ∂S.dVg := by
    rw [C83.W9.Setting.l2Inner, ← integral_indicator S.isOpen_Ω.measurableSet,
      ← integral_indicator hS₀_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hzΩ : z ∈ S.Ω
    · by_cases hzK : z ∈ K
      · simp [S₀, hzΩ, hzK]
      · simp [S₀, hzΩ, hzK, hTu_van z hzΩ hzK, C83.W9.Setting.fiberInner,
          C87.fiberMetricInner_zero_left]
    · simp [S₀, hzΩ]
  have hRHS_S₀ : S.l2Inner u Tsw = ∫ z in S₀, S.fiberInner z (u z) (Tsw z) ∂S.dVg := by
    rw [C83.W9.Setting.l2Inner, ← integral_indicator S.isOpen_Ω.measurableSet,
      ← integral_indicator hS₀_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hzΩ : z ∈ S.Ω
    · by_cases hzK : z ∈ K
      · simp [S₀, hzΩ, hzK]
      · simp [S₀, hzΩ, hzK, hTsw_van z hzΩ hzK, C83.W9.Setting.fiberInner,
          C87.fiberMetricInner_zero_right]
    · simp [S₀, hzΩ]
  have hLHS_chart :
      (∫ z in S₀, S.fiberInner z (Tu z) (w z) ∂S.dVg) =
        ∑ a : FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n,
            TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
              starRingEnd ℂ (C83.W9.tildeCoeff sys v_w a.1 a.2 y) := by
    have := isAddHaar_chartSpace n
    have hch := Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_complex
      (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
      sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
      (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
      (fun z => S.fiberInner z (Tu z) (w z))
    rw [C83.W9.Setting.dVg, hch]
    trans (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q,
        TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
          starRingEnd ℂ (C83.W9.tildeCoeff sys v_w a.1 a.2 y))
    · refine setIntegral_congr_fun hΨ_img_meas fun y hy => ?_
      have hz_inv : sys.Ψinv y ∈ S₀ := by
        rcases hy with ⟨z, hz, rfl⟩
        rwa [sys.left_inv z (hS₀_sub hz)]
      have hz_Uc : sys.Ψinv y ∈ sys.Uc := hS₀_sub hz_inv
      have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hy
      have hy_le : y.2 ≤ 0 := (hΨ_img_S₀ hy).le
      rw [sys.fiberInner_eq_orthoInner Tu w hz_Uc, C87.orthoInner]
      change (∑ I, ∑ J, sys.coeffIJ Tu I J (sys.Ψinv y) *
          starRingEnd ℂ (sys.coeffIJ w I J (sys.Ψinv y))) * (sys.tildeKappa y : ℂ) = _
      rw [← Fintype.sum_prod_type', Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [Tu, TangentialBesselOp.locFormTanBessel]
      rw [coeffIJ_ofCoeff_pqForm sys hz_Uc]
      simp only [hz_Uc, ↓reduceIte, hRight y hy_Uc]
      have htilde_w : starRingEnd ℂ (C83.W9.tildeCoeff sys v_w a.1 a.2 y) =
          (sys.tildeKappa y : ℂ) * (χ (sys.Ψinv y) : ℂ) *
            starRingEnd ℂ (sys.coeffIJ w a.1 a.2 (sys.Ψinv y)) := by
        simp only [C83.W9.tildeCoeff, hy_Uc, hy_le, and_self, ↓reduceIte]
        have hsm : sys.coeffIJ v_w a.1 a.2 (sys.Ψinv y) =
            (κ_mul_χ (sys.Ψinv y) : ℂ) * sys.coeffIJ w a.1 a.2 (sys.Ψinv y) := by
          change (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y))
            ((κ_mul_χ (sys.Ψinv y) : ℂ) • w (sys.Ψinv y))).coeff a.1 a.2 = _
          rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
          rfl
        rw [hsm, map_mul, Complex.conj_ofReal]
        simp only [κ_mul_χ, hz_Uc, ↓reduceIte, hRight y hy_Uc, Complex.ofReal_mul]
      rw [htilde_w]
      ring
    have hint_a : ∀ a : FormIdx n p q,
        IntegrableOn (fun y =>
          TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
            starRingEnd ℂ (C83.W9.tildeCoeff sys v_w a.1 a.2 y))
          (C83.W9.HalfSpaceOpen n) volume := fun a =>
      (htan_u a.1 a.2).integrable_mul (memLp_conj (htc_w a.1 a.2).1)
    have hcongr_H : (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q,
          TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
            starRingEnd ℂ (C83.W9.tildeCoeff sys v_w a.1 a.2 y)) =
        ∫ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
          TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
            starRingEnd ℂ (C83.W9.tildeCoeff sys v_w a.1 a.2 y) := by
      rw [← integral_indicator hΨ_img_meas, ← integral_indicator (measurableSet_halfSpaceOpen n)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
      · by_cases hyimg : y ∈ sys.Ψ '' S₀
        · simp [hyH, hyimg]
        · have h0 : ∀ a : FormIdx n p q, C83.W9.tildeCoeff sys v_w a.1 a.2 y = 0 :=
            fun a => (htc_w a.1 a.2).2.2 y hyH hyimg
          simp [hyH, hyimg, h0]
      · have hy_not_img : y ∉ sys.Ψ '' S₀ := fun h => hyH (hΨ_img_S₀ h)
        simp [hyH, hy_not_img]
    rw [hcongr_H]
    exact integral_finsetSum Finset.univ fun a _ => hint_a a
  have hRHS_chart :
      (∫ z in S₀, S.fiberInner z (u z) (Tsw z) ∂S.dVg) =
        ∑ a : FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n,
            C83.W9.tildeCoeff sys v_u a.1 a.2 y *
              starRingEnd ℂ
                (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w a.1 a.2) y) := by
    have := isAddHaar_chartSpace n
    have hch := Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_complex
      (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
      sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
      (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
      (fun z => S.fiberInner z (u z) (Tsw z))
    rw [C83.W9.Setting.dVg, hch]
    trans (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q,
        C83.W9.tildeCoeff sys v_u a.1 a.2 y *
          starRingEnd ℂ
            (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w a.1 a.2) y))
    · refine setIntegral_congr_fun hΨ_img_meas fun y hy => ?_
      have hz_inv : sys.Ψinv y ∈ S₀ := by
        rcases hy with ⟨z, hz, rfl⟩
        rwa [sys.left_inv z (hS₀_sub hz)]
      have hz_Uc : sys.Ψinv y ∈ sys.Uc := hS₀_sub hz_inv
      have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hy
      have hy_le : y.2 ≤ 0 := (hΨ_img_S₀ hy).le
      have hκ_pos : 0 < sys.tildeKappa y := sys.tildeKappa_pos hy_Uc
      rw [sys.fiberInner_eq_orthoInner u Tsw hz_Uc, C87.orthoInner]
      change (∑ I, ∑ J, sys.coeffIJ u I J (sys.Ψinv y) *
          starRingEnd ℂ (sys.coeffIJ Tsw I J (sys.Ψinv y))) * (sys.tildeKappa y : ℂ) = _
      rw [← Fintype.sum_prod_type', Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [Tsw, tanBesselMetricAdjoint]
      rw [coeffIJ_ofCoeff_pqForm sys hz_Uc]
      simp only [hz_Uc, ↓reduceIte, hRight y hy_Uc, hv_w_eq]
      have htilde_u : C83.W9.tildeCoeff sys v_u a.1 a.2 y =
          (χ (sys.Ψinv y) : ℂ) * sys.coeffIJ u a.1 a.2 (sys.Ψinv y) := by
        simp only [C83.W9.tildeCoeff, hy_Uc, hy_le, and_self, ↓reduceIte]
        change (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y))
          ((χ (sys.Ψinv y) : ℂ) • u (sys.Ψinv y))).coeff a.1 a.2 = _
        rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
        rfl
      rw [htilde_u, map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal]
      have hκ_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
      calc sys.coeffIJ u a.1 a.2 (sys.Ψinv y) *
            ((χ (sys.Ψinv y) : ℂ) / (sys.tildeKappa y : ℂ) *
              starRingEnd ℂ (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w a.1 a.2) y)) *
            (sys.tildeKappa y : ℂ)
          = (χ (sys.Ψinv y) : ℂ) * sys.coeffIJ u a.1 a.2 (sys.Ψinv y) *
              starRingEnd ℂ (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w a.1 a.2) y) *
              ((sys.tildeKappa y : ℂ) / (sys.tildeKappa y : ℂ)) := by ring
        _ = (χ (sys.Ψinv y) : ℂ) * sys.coeffIJ u a.1 a.2 (sys.Ψinv y) *
              starRingEnd ℂ (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w a.1 a.2) y) := by
            rw [div_self hκ_ne, mul_one]
    have hint_a : ∀ a : FormIdx n p q,
        IntegrableOn (fun y =>
          C83.W9.tildeCoeff sys v_u a.1 a.2 y *
            starRingEnd ℂ
              (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w a.1 a.2) y))
          (C83.W9.HalfSpaceOpen n) volume := fun a =>
      (htc_u a.1 a.2).1.integrable_mul (memLp_conj (htan_w a.1 a.2))
    have hcongr_H : (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q,
          C83.W9.tildeCoeff sys v_u a.1 a.2 y *
            starRingEnd ℂ
              (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w a.1 a.2) y)) =
        ∫ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
          C83.W9.tildeCoeff sys v_u a.1 a.2 y *
            starRingEnd ℂ
              (TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_w a.1 a.2) y) := by
      rw [← integral_indicator hΨ_img_meas, ← integral_indicator (measurableSet_halfSpaceOpen n)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
      · by_cases hyimg : y ∈ sys.Ψ '' S₀
        · simp [hyH, hyimg]
        · have h0 : ∀ a : FormIdx n p q, C83.W9.tildeCoeff sys v_u a.1 a.2 y = 0 :=
            fun a => (htc_u a.1 a.2).2.2 y hyH hyimg
          simp [hyH, hyimg, h0]
      · have hy_not_img : y ∉ sys.Ψ '' S₀ := fun h => hyH (hΨ_img_S₀ h)
        simp [hyH, hy_not_img]
    rw [hcongr_H]
    exact integral_finsetSum Finset.univ fun a _ => hint_a a
  rw [hLHS_S₀, hRHS_S₀, hLHS_chart, hRHS_chart]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact TangentialBesselOp.tanBesselL2_symm_halfSpace r m hm hδ (htc_u a.1 a.2).1 (htc_w a.1 a.2).1

end MetricAdjoint

section Step3SliceBounds

private lemma rpow_one_add_norm_sq_peetre {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : ℝ) (x y : E) :
    (1 + ‖x‖ ^ 2) ^ (s / 2) ≤
      2 ^ (|s| / 2) * (1 + ‖x - y‖ ^ 2) ^ (|s| / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
  have hbasic : ∀ a b : E, 1 + ‖a + b‖ ^ 2 ≤ 2 * (1 + ‖a‖ ^ 2) * (1 + ‖b‖ ^ 2) := fun a b => by
    have htr : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      calc ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
        _ = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ‖a‖ * ‖b‖ := by ring
        _ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 + (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
            linarith [sq_nonneg (‖a‖ - ‖b‖)]
        _ = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖a‖, sq_nonneg ‖b‖]
  by_cases hs : 0 ≤ s
  · have hxy : 1 + ‖x‖ ^ 2 ≤ 2 * (1 + ‖x - y‖ ^ 2) * (1 + ‖y‖ ^ 2) := by
      simpa [sub_add_cancel] using hbasic (x - y) y
    have hpow := Real.rpow_le_rpow (by positivity) hxy (by positivity : 0 ≤ s / 2)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hpow
    rwa [abs_of_nonneg hs]
  · have hs_neg : s < 0 := lt_of_not_ge hs
    have hyx : 1 + ‖y‖ ^ 2 ≤ 2 * (1 + ‖x - y‖ ^ 2) * (1 + ‖x‖ ^ 2) := by
      have h := hbasic (y - x) x
      simpa [sub_add_cancel, norm_sub_rev x y] using h
    have hpow := Real.rpow_le_rpow (by positivity) hyx (by linarith : 0 ≤ (-s) / 2)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hpow
    have h1 : (1 + ‖y‖ ^ 2) ^ ((-s) / 2) = ((1 + ‖y‖ ^ 2) ^ (s / 2))⁻¹ := by
      rw [← Real.rpow_neg (by positivity)]; ring_nf
    have h2 : (1 + ‖x‖ ^ 2) ^ ((-s) / 2) = ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹ := by
      rw [← Real.rpow_neg (by positivity)]; ring_nf
    rw [h1, h2] at hpow
    have hp1 : 0 < (1 + ‖x‖ ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hp2 : 0 < (1 + ‖y‖ ^ 2) ^ (s / 2) := Real.rpow_pos_of_pos (by positivity) _
    rw [abs_of_neg hs_neg]
    have hmul : (1 + ‖x‖ ^ 2) ^ (s / 2) ≤
        2 ^ (-s / 2) * (1 + ‖x - y‖ ^ 2) ^ (-s / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
      calc (1 + ‖x‖ ^ 2) ^ (s / 2)
          = ((1 + ‖y‖ ^ 2) ^ (s / 2)) * ((((1 + ‖y‖ ^ 2) ^ (s / 2))⁻¹) * (1 + ‖x‖ ^ 2) ^ (s / 2)) := by
              rw [mul_inv_cancel_left₀ hp2.ne']
        _ ≤ ((1 + ‖y‖ ^ 2) ^ (s / 2)) *
              ((2 ^ (-s / 2) * (1 + ‖x - y‖ ^ 2) ^ (-s / 2) * ((1 + ‖x‖ ^ 2) ^ (s / 2))⁻¹) *
                (1 + ‖x‖ ^ 2) ^ (s / 2)) := by
              gcongr
        _ = 2 ^ (-s / 2) * (1 + ‖x - y‖ ^ 2) ^ (-s / 2) * (1 + ‖y‖ ^ 2) ^ (s / 2) := by
              rw [mul_assoc (2 ^ (-s / 2) * _), inv_mul_cancel₀ hp1.ne', mul_one]
              ring
    simpa [neg_div] using hmul

private lemma tanRegSymbol_peetre_le {d : ℕ} (t : ℝ) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ξ η : C87.TangentialSpace d) :
    ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ ≤
      2 ^ (|t| / 2 + m) * (1 + ‖ξ - η‖ ^ 2) ^ (|t| / 2 + m) *
        ‖TangentialBesselOp.tanRegSymbol t δ m η‖ := by
  have heq : ∀ ζ : C87.TangentialSpace d,
      ‖TangentialBesselOp.tanRegSymbol t δ m ζ‖ =
        (1 + ‖ζ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ζ‖ ^ 2)) ^ (-(m : ℝ)) := fun ζ => by
    have h1 : TangentialBesselOp.tanRegSymbol t δ m ζ =
        ((1 + ‖ζ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ζ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) := by
      unfold TangentialBesselOp.tanRegSymbol; norm_cast
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq ξ, heq η]
  have hp1 := rpow_one_add_norm_sq_peetre t ξ η
  have hbasic : 1 + ‖η‖ ^ 2 ≤ 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖ξ‖ ^ 2) := by
    have htr : ‖η‖ ^ 2 ≤ 2 * ‖ξ - η‖ ^ 2 + 2 * ‖ξ‖ ^ 2 := by
      have h0 : η = -(ξ - η) + ξ := by abel
      calc ‖η‖ ^ 2 = ‖-(ξ - η) + ξ‖ ^ 2 := by rw [← h0]
        _ ≤ (‖-(ξ - η)‖ + ‖ξ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ = ‖ξ - η‖ ^ 2 + ‖ξ‖ ^ 2 + 2 * ‖ξ - η‖ * ‖ξ‖ := by rw [norm_neg]; ring
        _ ≤ 2 * ‖ξ - η‖ ^ 2 + 2 * ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ - η‖ - ‖ξ‖)]
    nlinarith [sq_nonneg ‖ξ - η‖, sq_nonneg ‖ξ‖]
  have hδ_le : 1 + δ * (1 + ‖η‖ ^ 2) ≤ 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) := by
    have h2 : 1 ≤ 2 * (1 + ‖ξ - η‖ ^ 2) := by nlinarith [sq_nonneg ‖ξ - η‖]
    nlinarith [mul_le_mul_of_nonneg_left hbasic hδ]
  have hδ_pow : (1 + δ * (1 + ‖η‖ ^ 2)) ^ (m : ℝ) ≤
      (2 ^ (m : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ)) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) := by
    have hp := Real.rpow_le_rpow (by positivity) hδ_le (Nat.cast_nonneg (α := ℝ) m)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hp
    exact hp
  have hδ_neg : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤
      2 ^ (m : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)) := by
    have hx_pos : 0 < (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) := by positivity
    have hy_pos : 0 < (1 + δ * (1 + ‖η‖ ^ 2)) ^ (m : ℝ) := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      ← div_eq_mul_inv, le_div_iff₀ hy_pos, inv_mul_le_iff₀ hx_pos]
    nlinarith [hδ_pow]
  have hmul := mul_le_mul hp1 hδ_neg (by positivity) (by positivity)
  have h2pow : (2 : ℝ) ^ (|t| / 2) * 2 ^ (m : ℝ) = 2 ^ (|t| / 2 + m) := by
    rw [← Real.rpow_add (by norm_num)]
  have hnormpow : (1 + ‖ξ - η‖ ^ 2) ^ (|t| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ) =
      (1 + ‖ξ - η‖ ^ 2) ^ (|t| / 2 + m) := by
    rw [← Real.rpow_add (by positivity)]
  calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))
      ≤ (2 ^ (|t| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|t| / 2) * (1 + ‖η‖ ^ 2) ^ (t / 2)) *
          (2 ^ (m : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ))) := hmul
    _ = (2 ^ (|t| / 2) * 2 ^ (m : ℝ)) * ((1 + ‖ξ - η‖ ^ 2) ^ (|t| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ)) *
          ((1 + ‖η‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ))) := by ring
    _ = 2 ^ (|t| / 2 + m) * (1 + ‖ξ - η‖ ^ 2) ^ (|t| / 2 + m) *
          ((1 + ‖η‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ))) := by rw [h2pow, hnormpow]

private lemma schur_lintegral_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K h g : E → ℝ≥0∞} (hKm : Measurable K) (hgm : Measurable g)
    {C_K : ℝ} (hC : 0 ≤ C_K)
    (hK : ∫⁻ ζ : E, K ζ ∂(dbarMeasureE E) ≤ ENNReal.ofReal C_K)
    (hh : ∀ ξ : E, h ξ ≤ ∫⁻ η : E, K (ξ - η) * g η ∂(dbarMeasureE E)) :
    ∫⁻ ξ : E, h ξ ^ 2 ∂(dbarMeasureE E) ≤
      ENNReal.ofReal (C_K ^ 2) * ∫⁻ η : E, g η ^ 2 ∂(dbarMeasureE E) := by
  let μ := dbarMeasureE E
  have hpoint : ∀ ξ : E, h ξ ^ 2 ≤ (∫⁻ ζ : E, K ζ ∂μ) * ∫⁻ η : E, K (ξ - η) * g η ^ 2 ∂μ := by
    intro ξ
    have hK_shift : Measurable fun η : E => K (ξ - η) := hKm.comp (continuous_const.sub continuous_id).measurable
    have h1 : h ξ ≤ (∫⁻ η : E, (K (ξ - η) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ η : E, (K (ξ - η) ^ (1 / 2 : ℝ) * g η) ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
      refine (hh ξ).trans ?_
      have hsplit : ∀ x : ℝ≥0∞, x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := fun x => by
        rw [← ENNReal.rpow_add_of_nonneg (x := x) (1 / 2 : ℝ) (1 / 2 : ℝ) (by norm_num) (by norm_num)]
        norm_num
      have heq : (fun η : E => K (ξ - η) * g η) =
          (fun η : E => K (ξ - η) ^ (1 / 2 : ℝ)) * (fun η : E => K (ξ - η) ^ (1 / 2 : ℝ) * g η) := by
        ext η
        simp only [Pi.mul_apply, ← mul_assoc]
        congr 1
        exact hsplit (K (ξ - η))
      rw [heq]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ ⟨by norm_num, by norm_num, by norm_num⟩
        (hK_shift.pow_const _).aemeasurable ((hK_shift.pow_const _).mul hgm).aemeasurable
    have hsq : h ξ ^ 2 ≤ (∫⁻ η : E, K (ξ - η) ∂μ) * ∫⁻ η : E, K (ξ - η) * g η ^ 2 ∂μ := by
      have ha : (∫⁻ η : E, (K (ξ - η) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) ∂μ) = ∫⁻ η : E, K (ξ - η) ∂μ := by
        refine lintegral_congr fun η => ?_
        rw [← ENNReal.rpow_mul]; norm_num
      have hb : (∫⁻ η : E, (K (ξ - η) ^ (1 / 2 : ℝ) * g η) ^ (2 : ℝ) ∂μ) =
          ∫⁻ η : E, K (ξ - η) * g η ^ 2 ∂μ := by
        refine lintegral_congr fun η => ?_
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ENNReal.rpow_two]
        norm_num
      rw [ha, hb] at h1
      calc h ξ ^ 2 = h ξ ^ (2 : ℝ) := (ENNReal.rpow_two _).symm
        _ ≤ ((∫⁻ η : E, K (ξ - η) ∂μ) ^ (1 / 2 : ℝ) *
              (∫⁻ η : E, K (ξ - η) * g η ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
            exact ENNReal.rpow_le_rpow h1 (by norm_num)
        _ = (∫⁻ η : E, K (ξ - η) ∂μ) * ∫⁻ η : E, K (ξ - η) * g η ^ 2 ∂μ := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            norm_num
    rwa [lintegral_sub_left_eq_self K ξ] at hsq
  have hswap : ∫⁻ ξ : E, (∫⁻ η : E, K (ξ - η) * g η ^ 2 ∂μ) ∂μ =
      (∫⁻ ζ : E, K ζ ∂μ) * ∫⁻ η : E, g η ^ 2 ∂μ := by
    have hm : Measurable (Function.uncurry fun ξ η : E => K (ξ - η) * g η ^ 2) :=
      (hKm.comp (continuous_fst.sub continuous_snd).measurable).mul ((hgm.pow_const 2).comp continuous_snd.measurable)
    rw [lintegral_lintegral_swap hm.aemeasurable]
    have hin : ∀ η : E, (∫⁻ ξ : E, K (ξ - η) * g η ^ 2 ∂μ) = (∫⁻ ζ : E, K ζ ∂μ) * g η ^ 2 := fun η => by
      have h1 : (∫⁻ ξ : E, K (ξ - η) * g η ^ 2 ∂μ) = (∫⁻ ξ : E, K (ξ - η) ∂μ) * g η ^ 2 :=
        lintegral_mul_const _ (hKm.comp (continuous_id.sub continuous_const).measurable)
      have htr : (∫⁻ ξ : E, K (ξ - η) ∂μ) = ∫⁻ ζ : E, K ζ ∂μ := lintegral_sub_right_eq_self K η
      rw [h1, htr]
    simp_rw [hin, lintegral_const_mul _ (hgm.pow_const 2)]
  calc ∫⁻ ξ : E, h ξ ^ 2 ∂μ
      ≤ ∫⁻ ξ : E, (∫⁻ ζ : E, K ζ ∂μ) * ∫⁻ η : E, K (ξ - η) * g η ^ 2 ∂μ ∂μ :=
        lintegral_mono hpoint
    _ = (∫⁻ ζ : E, K ζ ∂μ) * ∫⁻ ξ : E, (∫⁻ η : E, K (ξ - η) * g η ^ 2 ∂μ) ∂μ := by
        rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK)]
    _ = ((∫⁻ ζ : E, K ζ ∂μ) * ∫⁻ ζ : E, K ζ ∂μ) * ∫⁻ η : E, g η ^ 2 ∂μ := by rw [hswap, ← mul_assoc]
    _ ≤ ENNReal.ofReal (C_K ^ 2) * ∫⁻ η : E, g η ^ 2 ∂μ := by
        rw [sq, ENNReal.ofReal_mul hC]
        gcongr

private lemma tanRegSymbol_mono_le {d : ℕ} {s t : ℝ} (hst : s ≤ t) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ξ : C87.TangentialSpace d) :
    ‖TangentialBesselOp.tanRegSymbol s δ m ξ‖ ≤ ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ := by
  have heq : ∀ r : ℝ,
      ‖TangentialBesselOp.tanRegSymbol r δ m ξ‖ =
        (1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := fun r => by
    have h1 : TangentialBesselOp.tanRegSymbol r δ m ξ =
        ((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) := by
      unfold TangentialBesselOp.tanRegSymbol; norm_cast
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq s, heq t]
  have h1 : (1 : ℝ) ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
  have hp := Real.rpow_le_rpow_of_exponent_le h1 (by linarith : s / 2 ≤ t / 2)
  exact mul_le_mul_of_nonneg_right hp (by positivity)

private lemma tanRegSymbol_eq_rpow_mul {d : ℕ} (s t δ : ℝ) (m : ℕ) (ξ : C87.TangentialSpace d) :
    TangentialBesselOp.tanRegSymbol s δ m ξ =
      ((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) * TangentialBesselOp.tanRegSymbol t δ m ξ := by
  unfold TangentialBesselOp.tanRegSymbol
  norm_cast
  have hpos : (0 : ℝ) < 1 + ‖ξ‖ ^ 2 := by positivity
  rw [← mul_assoc, ← Real.rpow_add hpos]
  ring_nf

private lemma tanRegSymbol_ratio_peetre_le {d : ℕ} (s r : ℝ) (m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (ξ η : C87.TangentialSpace d) :
    ‖TangentialBesselOp.tanRegSymbol s δ m η‖ / ‖TangentialBesselOp.tanRegSymbol r δ m ξ‖ ≤
      2 ^ (|r| / 2 + m) * (1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2 + m) *
        (1 + ‖η‖ ^ 2) ^ ((s - r) / 2) := by
  have heq : ∀ (t : ℝ) (ζ : C87.TangentialSpace d),
      ‖TangentialBesselOp.tanRegSymbol t δ m ζ‖ =
        (1 + ‖ζ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ζ‖ ^ 2)) ^ (-(m : ℝ)) := fun t ζ => by
    have h1 : TangentialBesselOp.tanRegSymbol t δ m ζ =
        ((1 + ‖ζ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ζ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) := by
      unfold TangentialBesselOp.tanRegSymbol; norm_cast
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq s η, heq r ξ]
  have hp := rpow_one_add_norm_sq_peetre (-r) ξ η
  rw [abs_neg] at hp
  have hbasic : 1 + ‖ξ‖ ^ 2 ≤ 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + ‖η‖ ^ 2) := by
    have htr : ‖ξ‖ ^ 2 ≤ 2 * ‖ξ - η‖ ^ 2 + 2 * ‖η‖ ^ 2 := by
      have h0 : ξ = (ξ - η) + η := by abel
      calc ‖ξ‖ ^ 2 = ‖(ξ - η) + η‖ ^ 2 := by rw [← h0]
        _ ≤ (‖ξ - η‖ + ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
        _ = ‖ξ - η‖ ^ 2 + ‖η‖ ^ 2 + 2 * ‖ξ - η‖ * ‖η‖ := by ring
        _ ≤ 2 * ‖ξ - η‖ ^ 2 + 2 * ‖η‖ ^ 2 := by nlinarith [sq_nonneg (‖ξ - η‖ - ‖η‖)]
    nlinarith [sq_nonneg ‖ξ - η‖, sq_nonneg ‖η‖]
  have hδ_le : 1 + δ * (1 + ‖ξ‖ ^ 2) ≤ 2 * (1 + ‖ξ - η‖ ^ 2) * (1 + δ * (1 + ‖η‖ ^ 2)) := by
    have h2 : 1 ≤ 2 * (1 + ‖ξ - η‖ ^ 2) := by nlinarith [sq_nonneg ‖ξ - η‖]
    nlinarith [mul_le_mul_of_nonneg_left hbasic hδ.le]
  have hδ_pow : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) ≤
      (2 ^ (m : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ)) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (m : ℝ) := by
    have hq := Real.rpow_le_rpow (by positivity) hδ_le (Nat.cast_nonneg (α := ℝ) m)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)] at hq
    exact hq
  have hδ_ratio : (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)) / (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤
      2 ^ (m : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ) := by
    have hpos1 : 0 < (1 + δ * (1 + ‖η‖ ^ 2)) ^ (m : ℝ) := by positivity
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv, inv_inv, mul_comm,
      ← div_eq_mul_inv, div_le_iff₀ hpos1]
    exact hδ_pow
  have hξ_eq : ((1 + ‖ξ‖ ^ 2) ^ (r / 2))⁻¹ = (1 + ‖ξ‖ ^ 2) ^ ((-r) / 2) := by
    rw [← Real.rpow_neg (by positivity)]; ring_nf
  have hr_eq : (1 + ‖η‖ ^ 2) ^ (s / 2) * (1 + ‖η‖ ^ 2) ^ ((-r) / 2) =
      (1 + ‖η‖ ^ 2) ^ ((s - r) / 2) := by
    rw [← Real.rpow_add (by positivity)]; ring_nf
  have hpow2 : (2 : ℝ) ^ (|r| / 2) * 2 ^ (m : ℝ) = 2 ^ (|r| / 2 + m) := by
    rw [← Real.rpow_add (by norm_num)]
  have hpowN : (1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ) =
      (1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2 + m) := by
    rw [← Real.rpow_add (by positivity)]
  calc ((1 + ‖η‖ ^ 2) ^ (s / 2) * (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ))) /
        ((1 + ‖ξ‖ ^ 2) ^ (r / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)))
      = ((1 + ‖η‖ ^ 2) ^ (s / 2) * ((1 + ‖ξ‖ ^ 2) ^ (r / 2))⁻¹) *
          ((1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)) / (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) := by ring
    _ = ((1 + ‖η‖ ^ 2) ^ (s / 2) * (1 + ‖ξ‖ ^ 2) ^ ((-r) / 2)) *
          ((1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)) / (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))) := by rw [hξ_eq]
    _ ≤ ((1 + ‖η‖ ^ 2) ^ (s / 2) * (2 ^ (|r| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2) * (1 + ‖η‖ ^ 2) ^ ((-r) / 2))) *
          (2 ^ (m : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ)) := by
        gcongr
    _ = (2 ^ (|r| / 2) * 2 ^ (m : ℝ)) * ((1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ)) *
          ((1 + ‖η‖ ^ 2) ^ (s / 2) * (1 + ‖η‖ ^ 2) ^ ((-r) / 2)) := by ring
    _ = 2 ^ (|r| / 2 + m) * (1 + ‖ξ - η‖ ^ 2) ^ (|r| / 2 + m) * (1 + ‖η‖ ^ 2) ^ ((s - r) / 2) := by
        rw [hpow2, hpowN, hr_eq]

private noncomputable def chartTangDeriv {n : ℕ} (i : Fin (2 * n - 1))
    (g : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  fderiv ℝ g y (EuclideanSpace.single i 1, (0 : ℝ))

private lemma tsupport_chartTangDeriv_subset {n : ℕ} (i : Fin (2 * n - 1))
    (g : C87.ChartSpace n → ℂ) : tsupport (chartTangDeriv i g) ⊆ tsupport g := by
  refine closure_minimal (fun y hy => ?_) (isClosed_tsupport g)
  by_contra hnot
  have hev : g =ᶠ[nhds y] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ g y = 0 := by rw [hev.fderiv_eq]; simp
  exact hy (by simp [chartTangDeriv, hfd])

private lemma contDiff_chartTangDeriv {n : ℕ} (i : Fin (2 * n - 1))
    {g : C87.ChartSpace n → ℂ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (chartTangDeriv i g) := by
  have h1 : ContDiff ℝ ∞ (fun y => fderiv ℝ g y) := by
    simpa using hg.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

private lemma coordDeriv_iterate_slice {n : ℕ} (i : Fin (2 * n - 1)) (k : ℕ)
    {g : C87.ChartSpace n → ℂ} (hg : ContDiff ℝ ∞ g) (r : ℝ) :
    ∀ x' : C87.TangentialSpace (2 * n - 1),
      (coordDeriv i)^[k] (fun z' => g (z', r)) x' = (chartTangDeriv i)^[k] g (x', r) := by
  induction k generalizing g with
  | zero => intro x'; rfl
  | succ k ih =>
    intro x'
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hg1 : ContDiff ℝ ∞ (chartTangDeriv i g) := contDiff_chartTangDeriv i hg
    have hpt : (coordDeriv i fun z' => g (z', r)) = fun z' => chartTangDeriv i g (z', r) := by
      ext z'
      have hfd : HasFDerivAt g (fderiv ℝ g (z', r)) (z', r) :=
        (hg.differentiable (by simp)).differentiableAt.hasFDerivAt
      have hinl : HasFDerivAt (fun w : C87.TangentialSpace (2 * n - 1) => (w, r))
          (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ) z' :=
        (hasFDerivAt_id z').prodMk (hasFDerivAt_const r z')
      have hcomp := (hfd.comp z' hinl).fderiv
      change (fderiv ℝ (g ∘ fun w => (w, r)) z') (EuclideanSpace.single i 1) =
        (fderiv ℝ g (z', r)) (EuclideanSpace.single i 1, (0 : ℝ))
      rw [hcomp]
      simp
    rw [hpt]
    exact ih hg1 x'

private lemma uniform_slice_weighted_fourierHat_L1_bound {n : ℕ} {ψ : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (M / 2)) * ‖fourierHat (fun x' => ψ (x', r)) ζ‖ₑ
        ∂(dbarMeasureE (C87.TangentialSpace (2 * n - 1))) ≤ ENNReal.ofReal C := by
  let d : ℕ := 2 * n - 1
  let E := C87.TangentialSpace d
  let μ := dbarMeasureE E
  let N : ℕ := Nat.ceil (max M 0 / 2) + (n + 1)
  have hM_le : M / 2 ≤ ((N - (n + 1) : ℕ) : ℝ) := by
    have hsub : ((N - (n + 1) : ℕ) : ℝ) = (Nat.ceil (max M 0 / 2) : ℝ) := by
      simp [N]
    rw [hsub]
    exact (div_le_div_of_nonneg_right (le_max_left M 0) (by norm_num)).trans (Nat.le_ceil _)
  have hK_fst : IsCompact (Prod.fst '' tsupport ψ) := hψ_cs.image continuous_fst
  obtain ⟨R, hR_sub⟩ := hK_fst.isBounded.subset_closedBall (0 : E)
  let R0 : ℝ := max R 0
  have hR0_sub : Prod.fst '' tsupport ψ ⊆ Metric.closedBall (0 : E) R0 :=
    hR_sub.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  let volR : ℝ := (volume (Metric.closedBall (0 : E) R0)).toReal
  have hvolR_nonneg : 0 ≤ volR := ENNReal.toReal_nonneg
  have hex_bound : ∀ i : Fin d, ∃ B_i : ℝ, 0 ≤ B_i ∧
      ∀ y : C87.ChartSpace n, ‖(chartTangDeriv i)^[2 * N] ψ y‖ ≤ B_i := by
    intro i
    have hcd : ContDiff ℝ ∞ ((chartTangDeriv i)^[2 * N] ψ) := by
      have hgen : ∀ k : ℕ, ContDiff ℝ ∞ ((chartTangDeriv i)^[k] ψ) := by
        intro k; induction k with
        | zero => simpa using hψ_cd
        | succ k ih => simpa [Function.iterate_succ_apply'] using contDiff_chartTangDeriv i ih
      exact hgen (2 * N)
    have hts : tsupport ((chartTangDeriv i)^[2 * N] ψ) ⊆ tsupport ψ := by
      have hgen : ∀ k : ℕ, tsupport ((chartTangDeriv i)^[k] ψ) ⊆ tsupport ψ := by
        intro k; induction k with
        | zero => exact Set.Subset.rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (tsupport_chartTangDeriv_subset i _).trans ih
      exact hgen (2 * N)
    have hcs : HasCompactSupport ((chartTangDeriv i)^[2 * N] ψ) :=
      hψ_cs.of_isClosed_subset (isClosed_tsupport _) hts
    obtain ⟨B0, hB0⟩ := hcs.exists_bound_of_continuous hcd.continuous
    exact ⟨max B0 0, le_max_right _ _, fun y => (hB0 y).trans (le_max_left _ _)⟩
  choose B_i hB_i_nonneg hB_i_le using hex_bound
  have h0_bound : ∃ B0 : ℝ, 0 ≤ B0 ∧ ∀ y : C87.ChartSpace n, ‖ψ y‖ ≤ B0 := by
    obtain ⟨B, hB⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
    exact ⟨max B 0, le_max_right _ _, fun y => (hB y).trans (le_max_left _ _)⟩
  obtain ⟨B0, hB0_nonneg, hB0_le⟩ := h0_bound
  let A : ℝ := ((d + 1 : ℕ) : ℝ) ^ N * (volR * B0 + ∑ i : Fin d, volR * B_i i)
  have hA_nonneg : 0 ≤ A := by
    refine mul_nonneg (by positivity) (add_nonneg (mul_nonneg hvolR_nonneg hB0_nonneg) ?_)
    exact Finset.sum_nonneg fun i _ => mul_nonneg hvolR_nonneg (hB_i_nonneg i)
  have hpt : ∀ (r : ℝ) (ζ : E),
      (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierHat (fun x' => ψ (x', r)) ζ‖ ≤ A := by
    intro r ζ
    let ψr : E → ℂ := fun x' => ψ (x', r)
    have hψr_cd : ContDiff ℝ ∞ ψr := hψ_cd.comp (contDiff_id.prodMk contDiff_const)
    have hψr_ts : tsupport ψr ⊆ Metric.closedBall (0 : E) R0 := by
      refine closure_minimal (fun x' hx' => ?_) Metric.isClosed_closedBall
      have hx_supp : (x', r) ∈ tsupport ψ := subset_tsupport ψ hx'
      exact hR0_sub ⟨(x', r), hx_supp, rfl⟩
    have hψr_cs : HasCompactSupport ψr :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R0)
        (fun x' hx' => hψr_ts (subset_tsupport ψr hx'))
    have hL1_bound : ∀ (f : C87.ChartSpace n → ℂ) (Bf : ℝ), 0 ≤ Bf → Continuous f →
        tsupport f ⊆ tsupport ψ → (∀ y, ‖f y‖ ≤ Bf) →
        ‖fourierHat (fun x' => f (x', r)) ζ‖ ≤ volR * Bf := by
      intro f Bf hBf hf_cont hts hf_le
      have hf_zero : ∀ x' ∉ Metric.closedBall (0 : E) R0, f (x', r) = 0 := fun x' hx' => by
        have hnot : (x', r) ∉ tsupport ψ := fun hm => hx' (hR0_sub ⟨(x', r), hm, rfl⟩)
        exact image_eq_zero_of_notMem_tsupport fun hm => hnot (hts hm)
      have hf_meas : AEStronglyMeasurable (fun x' : E => ‖f (x', r)‖)
          (volume.restrict (Metric.closedBall (0 : E) R0)) :=
        (hf_cont.comp (continuous_id.prodMk continuous_const)).norm.continuousOn.aestronglyMeasurable
          measurableSet_closedBall
      calc ‖fourierHat (fun x' => f (x', r)) ζ‖
          ≤ ∫ x' : E, ‖f (x', r)‖ ∂volume := by
            unfold fourierHat
            refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
            filter_upwards with x'
            rw [norm_mul, show (-Complex.I * ↑(inner ℝ x' ζ)) = ↑(-inner ℝ x' ζ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, one_mul]
        _ = ∫ x' in Metric.closedBall (0 : E) R0, ‖f (x', r)‖ ∂volume := by
            symm
            refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x' hx' => ?_
            simp [hf_zero x' hx']
        _ ≤ ∫ x' in Metric.closedBall (0 : E) R0, Bf ∂volume := by
            refine setIntegral_mono_on ?_ ?_ measurableSet_closedBall (fun x' _ => hf_le (x', r))
            · refine (integrableOn_const (C := Bf) (hs := measure_closedBall_lt_top.ne)).mono' hf_meas ?_
              filter_upwards with x'
              simpa [Real.norm_of_nonneg hBf] using hf_le (x', r)
            · exact integrableOn_const (hs := measure_closedBall_lt_top.ne)
        _ = volR * Bf := by
            simp [Measure.real_def, volR, smul_eq_mul]
    let vals : Option (Fin d) → ℝ := fun o => match o with
      | none => 1
      | some i => (ζ.ofLp i) ^ 2
    have hvals_nonneg : ∀ o, 0 ≤ vals o := fun o => by cases o <;> positivity
    have hsum_vals : 1 + ‖ζ‖ ^ 2 = ∑ o : Option (Fin d), vals o := by
      rw [Fintype.sum_option, EuclideanSpace.norm_sq_eq]
      simp [vals, Real.norm_eq_abs, sq_abs]
    obtain ⟨o0, _, ho0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Option (Fin d))) vals
      ⟨none, Finset.mem_univ none⟩
    have hpow_le : (1 + ‖ζ‖ ^ 2) ^ N ≤ ((d + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i : Fin d, ((ζ.ofLp i) ^ 2) ^ N) := by
      have hcard : (Finset.univ : Finset (Option (Fin d))).card = d + 1 := by simp
      have h1 : 1 + ‖ζ‖ ^ 2 ≤ ((d + 1 : ℕ) : ℝ) * vals o0 := by
        rw [hsum_vals]
        calc ∑ o : Option (Fin d), vals o
            ≤ ∑ _o : Option (Fin d), vals o0 := Finset.sum_le_sum fun o ho => ho0_max o ho
          _ = ((d + 1 : ℕ) : ℝ) * vals o0 := by simp [hcard]
      have h2 := pow_le_pow_left₀ (by positivity) h1 N
      rw [mul_pow] at h2
      have h3 : (vals o0) ^ N ≤ ∑ o : Option (Fin d), (vals o) ^ N :=
        Finset.single_le_sum (fun o _ => pow_nonneg (hvals_nonneg o) N) (Finset.mem_univ o0)
      have h4 : ∑ o : Option (Fin d), (vals o) ^ N = 1 + ∑ i : Fin d, ((ζ.ofLp i) ^ 2) ^ N := by
        rw [Fintype.sum_option]; simp [vals]
      calc (1 + ‖ζ‖ ^ 2) ^ N ≤ ((d + 1 : ℕ) : ℝ) ^ N * (vals o0) ^ N := h2
        _ ≤ ((d + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i : Fin d, ((ζ.ofLp i) ^ 2) ^ N) := by
            gcongr; exact h3.trans_eq h4
    have hi_term : ∀ i : Fin d, ((ζ.ofLp i) ^ 2) ^ N * ‖fourierHat ψr ζ‖ ≤ volR * B_i i := by
      intro i
      have hnorm : ((ζ.ofLp i) ^ 2) ^ N = ‖(Complex.I * (ζ.ofLp i : ℂ)) ^ (2 * N)‖ := by
        rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          ← sq_abs (ζ.ofLp i), ← pow_mul, mul_comm 2 N]
      have hfhat := fourierHat_coordDeriv_iterate_of_smooth_compact hψr_cd hψr_cs i (2 * N) ζ
      rw [hnorm, ← norm_mul, ← hfhat]
      have heq_f : (coordDeriv i)^[2 * N] ψr = fun x' => (chartTangDeriv i)^[2 * N] ψ (x', r) := by
        ext x'; exact coordDeriv_iterate_slice i (2 * N) hψ_cd r x'
      rw [heq_f]
      have hcd_i : ContDiff ℝ ∞ ((chartTangDeriv i)^[2 * N] ψ) := by
        have hgen : ∀ k : ℕ, ContDiff ℝ ∞ ((chartTangDeriv i)^[k] ψ) := by
          intro k; induction k with
          | zero => simpa using hψ_cd
          | succ k ih => simpa [Function.iterate_succ_apply'] using contDiff_chartTangDeriv i ih
        exact hgen (2 * N)
      refine hL1_bound ((chartTangDeriv i)^[2 * N] ψ) (B_i i) (hB_i_nonneg i) hcd_i.continuous ?_ (hB_i_le i)
      have hgen : ∀ k : ℕ, tsupport ((chartTangDeriv i)^[k] ψ) ⊆ tsupport ψ := by
        intro k; induction k with
        | zero => exact Set.Subset.rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply']
          exact (tsupport_chartTangDeriv_subset i _).trans ih
      exact hgen (2 * N)
    calc (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierHat ψr ζ‖
        ≤ ((d + 1 : ℕ) : ℝ) ^ N * (1 + ∑ i : Fin d, ((ζ.ofLp i) ^ 2) ^ N) * ‖fourierHat ψr ζ‖ := by
            gcongr
      _ = ((d + 1 : ℕ) : ℝ) ^ N * (‖fourierHat ψr ζ‖ + ∑ i : Fin d, ((ζ.ofLp i) ^ 2) ^ N * ‖fourierHat ψr ζ‖) := by
            rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
      _ ≤ ((d + 1 : ℕ) : ℝ) ^ N * (volR * B0 + ∑ i : Fin d, volR * B_i i) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (hL1_bound ψ B0 hB0_nonneg hψ_cd.continuous Set.Subset.rfl hB0_le)
              (Finset.sum_le_sum fun i _ => hi_term i)) (by positivity)
      _ = A := rfl
  have h2_d : (d : ℝ) < (2 * (n + 1 : ℕ) : ℝ) := by
    have : d ≤ 2 * n := Nat.sub_le _ _
    have : (d : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast this
    push_cast; linarith
  have hI_vol : Integrable (fun ζ : E => (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) volume := by
    have h := Catlin.Standard.Calculus.IntegrabilityBracket.integrable_one_add_norm_sq_rpow_neg_half_euclidean
      (d := d) (s := (2 * (n + 1 : ℕ) : ℝ)) h2_d
    refine h.congr (Filter.Eventually.of_forall fun ζ => ?_)
    rw [show -(2 * ((n + 1 : ℕ) : ℝ)) / 2 = -((n + 1 : ℕ) : ℝ) by ring]
  have hμ_smul : μ = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ d) • (volume : Measure E) := by
    change dbarMeasureE E = _
    unfold dbarMeasureE
    have hfd : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
    rw [hfd]
  let I_val : ℝ := (2 * Real.pi)⁻¹ ^ d * A * ∫ ζ : E, (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) ∂volume
  have hI_nonneg : 0 ≤ ∫ ζ : E, (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) ∂volume :=
    integral_nonneg fun _ => by positivity
  refine ⟨I_val, by positivity, fun r => ?_⟩
  have hpoint_le : ∀ ζ : E,
      ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (M / 2)) * ‖fourierHat (fun x' => ψ (x', r)) ζ‖ₑ ≤
        ENNReal.ofReal (A * (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) := by
    intro ζ
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (1 : ℝ) ≤ 1 + ‖ζ‖ ^ 2 := by nlinarith [sq_nonneg ‖ζ‖]
    have hM' : (1 + ‖ζ‖ ^ 2) ^ (M / 2) ≤ (1 + ‖ζ‖ ^ 2) ^ ((N - (n + 1) : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1 hM_le
    have hpow_eq : (1 + ‖ζ‖ ^ 2) ^ ((N - (n + 1) : ℕ) : ℝ) =
        (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) * (1 + ‖ζ‖ ^ 2) ^ N := by
      have hle : n + 1 ≤ N := Nat.le_add_left _ _
      rw [← Real.rpow_natCast (1 + ‖ζ‖ ^ 2) N, ← Real.rpow_add (by positivity), Nat.cast_sub hle]
      congr 1; ring
    calc (1 + ‖ζ‖ ^ 2) ^ (M / 2) * ‖fourierHat (fun x' => ψ (x', r)) ζ‖
        ≤ (1 + ‖ζ‖ ^ 2) ^ ((N - (n + 1) : ℕ) : ℝ) * ‖fourierHat (fun x' => ψ (x', r)) ζ‖ := by gcongr
      _ = (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) * ((1 + ‖ζ‖ ^ 2) ^ N * ‖fourierHat (fun x' => ψ (x', r)) ζ‖) := by
          rw [hpow_eq, mul_assoc]
      _ ≤ (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) * A := by gcongr; exact hpt r ζ
      _ = A * (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) := mul_comm _ _
  calc ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (M / 2)) * ‖fourierHat (fun x' => ψ (x', r)) ζ‖ₑ ∂μ
      ≤ ∫⁻ ζ : E, ENNReal.ofReal (A * (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) ∂μ := lintegral_mono hpoint_le
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ d) *
          ∫⁻ ζ : E, ENNReal.ofReal (A * (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ))) ∂volume := by
        rw [hμ_smul, lintegral_smul_measure, smul_eq_mul]
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ ^ d) *
          ENNReal.ofReal (∫ ζ : E, A * (1 + ‖ζ‖ ^ 2) ^ (-((n + 1 : ℕ) : ℝ)) ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hI_vol.const_mul A)
          (Filter.Eventually.of_forall fun _ => by positivity)]
    _ = ENNReal.ofReal I_val := by
        rw [integral_const_mul, ← ENNReal.ofReal_mul (by positivity)]
        simp [I_val, mul_assoc]

private def SliceCCInfOnHalfSpace {n : ℕ} (f : C87.ChartSpace n → ℂ) : Prop :=
  AEStronglyMeasurable (fun w => if w.2 < 0 then f w else 0) volume ∧
    ∀ r : ℝ, r < 0 →
      ContDiff ℝ ∞ (fun x' => f (x', r)) ∧ HasCompactSupport (fun x' => f (x', r))


private lemma fourierHat_mul_fourierInvHat_eq_conv {n : ℕ} {ψ : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) (r : ℝ)
    {g : C87.TangentialSpace (2 * n - 1) → ℂ}
    (hg : Integrable g (dbarMeasureE (C87.TangentialSpace (2 * n - 1)))) :
    let E := C87.TangentialSpace (2 * n - 1)
    let μ := dbarMeasureE E
    let ψr : E → ℂ := fun x' => ψ (x', r)
    let u : E → ℂ := fun x' => ψr x' * fourierInvHat g x'
    Integrable u volume ∧ MemLp u 2 volume ∧ Continuous u ∧ HasCompactSupport u ∧
      (∀ ξ : E, fourierHat u ξ = ∫ ζ : E, fourierHat ψr (ξ - ζ) * g ζ ∂μ) ∧
      Integrable (fourierHat u) μ ∧
      (∀ x' : E, fourierInvHat (fourierHat u) x' = u x') := by
  intro E μ ψr u
  have hψr_cd : ContDiff ℝ ∞ ψr := hψ_cd.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨R, hR⟩ := (hψ_cs.image continuous_fst).isBounded.subset_closedBall (0 : E)
  have hψr_cs : HasCompactSupport ψr := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' => ?_
    exact hR ⟨(x', r), subset_tsupport ψ hx', rfl⟩
  have hg_vol : Integrable g volume :=
    memLp_one_iff_integrable.mp (memLp_volume_of_memLp_dbar E (memLp_one_iff_integrable.mpr hg))
  have hinv_eq : fourierInvHat g =
      fourierHat (fun η => (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) * g (-η)) :=
    funext fun x => fourierInvHat_eq_fourierHat_neg g x
  have hg_neg_int : Integrable
      (fun η : E => (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) * g (-η)) volume :=
    (hg_vol.comp_neg).const_mul _
  have hinv_cont : Continuous (fourierInvHat g) := by
    rw [hinv_eq]
    exact continuous_fourierHat hg_neg_int
  have hu_cont : Continuous u := hψr_cd.continuous.mul hinv_cont
  have hu_cs : HasCompactSupport u := hψr_cs.mul_right
  have hu_int : Integrable u volume := hu_cont.integrable_of_hasCompactSupport hu_cs
  have hψr_mem2 : MemLp ψr 2 volume := memLp_two_of_contDiff_hasCompactSupport hψr_cd hψr_cs
  have hinv_bnd : ∀ x' : E, ‖fourierInvHat g x'‖ ≤ ∫ ζ : E, ‖g ζ‖ ∂μ := fun x' => by
    unfold fourierInvHat
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
    filter_upwards with ζ
    rw [norm_mul,
      show (Complex.I * ↑(inner ℝ x' ζ)) = ↑(inner ℝ x' ζ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hu_mem2 : MemLp u 2 volume := by
    refine hψr_mem2.of_le_mul (c := ∫ ζ : E, ‖g ζ‖ ∂μ) hu_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x' => ?_)
    rw [norm_mul, mul_comm ‖ψr x'‖]
    exact mul_le_mul_of_nonneg_right (hinv_bnd x') (norm_nonneg _)
  have hψr_int : Integrable ψr volume := integrable_of_contDiff_hasCompactSupport hψr_cd hψr_cs
  have hconv : ∀ ξ : E, fourierHat u ξ = ∫ ζ : E, fourierHat ψr (ξ - ζ) * g ζ ∂μ := by
    intro ξ
    let F : E → E → ℂ := fun x' ζ =>
      (Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * ψr x') *
        (Complex.exp (Complex.I * ↑(inner ℝ x' ζ)) * g ζ)
    have hF_asm : AEStronglyMeasurable (Function.uncurry F) (volume.prod μ) := by
      have h1 : Continuous (fun p : E × E => Complex.exp (-Complex.I * ↑(inner ℝ p.1 ξ)) * ψr p.1) :=
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).mul hψr_cd.continuous).comp continuous_fst
      have h2 : Continuous (fun p : E × E => Complex.exp (Complex.I * ↑(inner ℝ p.1 p.2))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_fst.inner continuous_snd)))
      exact h1.aestronglyMeasurable.mul
        (h2.aestronglyMeasurable.mul (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
    have hF_norm : ∀ p : E × E, ‖Function.uncurry F p‖ = ‖ψr p.1‖ * ‖g p.2‖ := fun p => by
      dsimp only [Function.uncurry, F]
      rw [norm_mul, norm_mul, norm_mul,
        show (-Complex.I * ↑(inner ℝ p.1 ξ)) = ↑(-inner ℝ p.1 ξ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul,
        show (Complex.I * ↑(inner ℝ p.1 p.2)) = ↑(inner ℝ p.1 p.2) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hF_int : Integrable (Function.uncurry F) (volume.prod μ) := by
      refine Integrable.mono' (hψr_int.norm.mul_prod hg.norm) hF_asm ?_
      filter_upwards with p
      rw [hF_norm]
    have hswap := integral_integral_swap hF_int
    have hLHS : fourierHat u ξ = ∫ x' : E, (∫ ζ : E, F x' ζ ∂μ) ∂volume := by
      unfold fourierHat
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
      dsimp [u, F, fourierInvHat]
      simp_rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      ring
    have hRHS : ∫ ζ : E, (∫ x' : E, F x' ζ ∂volume) ∂μ =
        ∫ ζ : E, fourierHat ψr (ξ - ζ) * g ζ ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      dsimp [F, fourierHat]
      rw [← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
      have hexp : Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * Complex.exp (Complex.I * ↑(inner ℝ x' ζ)) =
          Complex.exp (-Complex.I * ↑(inner ℝ x' (ξ - ζ))) := by
        rw [← Complex.exp_add]
        congr 1
        rw [inner_sub_right]
        push_cast; ring
      calc (Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * ψr x') *
              (Complex.exp (Complex.I * ↑(inner ℝ x' ζ)) * g ζ)
          = (Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * Complex.exp (Complex.I * ↑(inner ℝ x' ζ))) *
              ψr x' * g ζ := by ring
        _ = Complex.exp (-Complex.I * ↑(inner ℝ x' (ξ - ζ))) * ψr x' * g ζ := by rw [hexp]
    rw [hLHS, hswap, hRHS]
  have hu_hat_cont : Continuous (fourierHat u) := continuous_fourierHat hu_int
  have hψr_hat_int : Integrable (fourierHat ψr) μ := integrable_fourierHat_of_smooth_compact hψr_cd hψr_cs
  have hu_hat_int : Integrable (fourierHat u) μ := by
    refine ⟨hu_hat_cont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hbound : ∀ ξ : E, ‖fourierHat u ξ‖ₑ ≤ ∫⁻ ζ : E, ‖fourierHat ψr (ξ - ζ)‖ₑ * ‖g ζ‖ₑ ∂μ := fun ξ => by
      rw [hconv ξ]
      refine (enorm_integral_le_lintegral_enorm _).trans_eq (lintegral_congr fun ζ => enorm_mul _ _)
    have hm_prod : AEMeasurable (Function.uncurry fun ξ ζ : E => ‖fourierHat ψr (ξ - ζ)‖ₑ * ‖g ζ‖ₑ) (μ.prod μ) := by
      have h1 : Continuous fun p : E × E => ‖fourierHat ψr (p.1 - p.2)‖ₑ :=
        (continuous_fourierHat hψr_int).comp (continuous_fst.sub continuous_snd) |>.enorm
      have h2 : AEMeasurable (fun p : E × E => ‖g p.2‖ₑ) (μ.prod μ) :=
        (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).enorm
      exact h1.aemeasurable.mul h2
    have hlt : ∫⁻ ξ : E, (∫⁻ ζ : E, ‖fourierHat ψr (ξ - ζ)‖ₑ * ‖g ζ‖ₑ ∂μ) ∂μ < ⊤ := by
      rw [lintegral_lintegral_swap hm_prod]
      have hin : ∀ ζ : E, (∫⁻ ξ : E, ‖fourierHat ψr (ξ - ζ)‖ₑ * ‖g ζ‖ₑ ∂μ) =
          (∫⁻ z : E, ‖fourierHat ψr z‖ₑ ∂μ) * ‖g ζ‖ₑ := fun ζ => by
        have h1 : (∫⁻ ξ : E, ‖fourierHat ψr (ξ - ζ)‖ₑ * ‖g ζ‖ₑ ∂μ) =
            (∫⁻ ξ : E, ‖fourierHat ψr (ξ - ζ)‖ₑ ∂μ) * ‖g ζ‖ₑ :=
          lintegral_mul_const _ ((continuous_fourierHat hψr_int).comp (continuous_id.sub continuous_const)).enorm.measurable
        have htr : (∫⁻ ξ : E, ‖fourierHat ψr (ξ - ζ)‖ₑ ∂μ) = ∫⁻ z : E, ‖fourierHat ψr z‖ₑ ∂μ :=
          lintegral_sub_right_eq_self (fun z : E => ‖fourierHat ψr z‖ₑ) ζ
        rw [h1, htr]
      simp_rw [hin, lintegral_const_mul' _ _ (ne_top_of_lt hψr_hat_int.2)]
      exact ENNReal.mul_lt_top hψr_hat_int.2 hg.2
    exact (lintegral_mono hbound).trans_lt hlt
  exact ⟨hu_int, hu_mem2, hu_cont, hu_cs, hconv, hu_hat_int, fun x' =>
    fourierInvHat_fourierHat_eq_of_integrable hu_int hu_hat_int hu_cont.continuousAt⟩

private lemma tanRegSymbol_norm_le_inv {d m : ℕ} {t δ : ℝ} (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ)
    (ξ : C87.TangentialSpace d) :
    ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ ≤ δ⁻¹ ^ m := by
  have h1 : TangentialBesselOp.tanRegSymbol t δ m ξ =
      ((1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) := by
    unfold TangentialBesselOp.tanRegSymbol; norm_cast
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hx : 1 ≤ 1 + ‖ξ‖ ^ 2 := by nlinarith [sq_nonneg ‖ξ‖]
  have hp1 : (1 + ‖ξ‖ ^ 2) ^ (t / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (m : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hp3 : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) ≤ (δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) (by linarith) (Nat.cast_nonneg m))
  calc (1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ))
      ≤ (1 + ‖ξ‖ ^ 2) ^ (m : ℝ) * (δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by gcongr
    _ = (1 + ‖ξ‖ ^ 2) ^ (m : ℝ) * (δ ^ (-(m : ℝ)) * (1 + ‖ξ‖ ^ 2) ^ (-(m : ℝ))) := by
        rw [Real.mul_rpow hδ.le (by positivity)]
    _ = δ⁻¹ ^ m := by
        rw [mul_left_comm, ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, mul_one,
          Real.rpow_neg hδ.le, Real.rpow_natCast, inv_pow]

private lemma tanBesselL2_slice_props {n : ℕ} {f : C87.ChartSpace n → ℂ} (hf : SliceCCInfOnHalfSpace f)
    {t δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) :
    let E := C87.TangentialSpace (2 * n - 1)
    let μ := dbarMeasureE E
    (∀ r : ℝ, r < 0 →
      let fr : E → ℂ := fun x' => f (x', r)
      let gr : E → ℂ := fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat fr ξ
      Integrable gr μ ∧ MemLp gr 2 μ ∧
        (∀ x' : E, TangentialBesselOp.tanBesselL2 t δ m f (x', r) = fourierInvHat gr x') ∧
        MemLp (fun x' : E => TangentialBesselOp.tanBesselL2 t δ m f (x', r)) 2 volume ∧
        ∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 t δ m f (x', r)‖ₑ ^ 2 ∂volume =
          ∫⁻ ξ : E, ‖gr ξ‖ₑ ^ 2 ∂μ) := by
  intro E μ
  have h1_cond :
      AEStronglyMeasurable (fun w : C87.ChartSpace n => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) volume ∧
        ∀ r ∈ Set.Iio (0 : ℝ),
          Integrable (fun x' : E => f (x', r)) volume ∧
            Integrable (fun ξ : E => TangentialBesselOp.tanRegSymbol t δ m ξ *
              fourierHat (fun x' : E => f (x', r)) ξ) μ := by
    refine ⟨by simpa [Set.mem_Iio] using hf.1, fun r hr => ?_⟩
    obtain ⟨hcd, hcs⟩ := hf.2 r hr
    have hfr_int : Integrable (fun x' : E => f (x', r)) volume :=
      integrable_of_contDiff_hasCompactSupport hcd hcs
    have hhat_int : Integrable (fourierHat (fun x' : E => f (x', r))) μ :=
      integrable_fourierHat_of_smooth_compact hcd hcs
    have hsym_meas : Measurable (TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m) :=
      (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol t hδ.le m).1.continuous.measurable
    have hgr_int : Integrable (fun ξ : E => TangentialBesselOp.tanRegSymbol t δ m ξ *
        fourierHat (fun x' : E => f (x', r)) ξ) μ := by
      refine Integrable.mono' (hhat_int.norm.const_mul (δ⁻¹ ^ m))
        (hsym_meas.aestronglyMeasurable.mul hhat_int.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (tanRegSymbol_norm_le_inv hm hδ ξ) (norm_nonneg _)
    exact ⟨hfr_int, hgr_int⟩
  intro r hr
  obtain ⟨hcd, hcs⟩ := hf.2 r hr
  have hfr_int : Integrable (fun x' : E => f (x', r)) volume := (h1_cond.2 r hr).1
  have hfr_mem2 : MemLp (fun x' : E => f (x', r)) 2 volume := memLp_two_of_contDiff_hasCompactSupport hcd hcs
  have hgr_int : Integrable (fun ξ : E => TangentialBesselOp.tanRegSymbol t δ m ξ *
      fourierHat (fun x' : E => f (x', r)) ξ) μ := (h1_cond.2 r hr).2
  have hhat_mem2 : MemLp (fourierHat (fun x' : E => f (x', r))) 2 μ :=
    memLp_two_fourierHat_of_integrable hfr_int hfr_mem2
  have hsym_meas : Measurable (TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m) :=
    (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol t hδ.le m).1.continuous.measurable
  have hgr_mem2 : MemLp (fun ξ : E => TangentialBesselOp.tanRegSymbol t δ m ξ *
      fourierHat (fun x' : E => f (x', r)) ξ) 2 μ :=
    hhat_mem2.of_le_mul (hsym_meas.aestronglyMeasurable.mul hhat_mem2.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (tanRegSymbol_norm_le_inv hm hδ ξ) (norm_nonneg _))
  have heq : ∀ x' : E, TangentialBesselOp.tanBesselL2 t δ m f (x', r) =
      fourierInvHat (fun ξ : E => TangentialBesselOp.tanRegSymbol t δ m ξ *
        fourierHat (fun z' : E => f (z', r)) ξ) x' := fun x' => by
    dsimp only [TangentialBesselOp.tanBesselL2, TangentialBesselOp.tanBesselOnRegion]
    simp only [hr, ↓reduceIte]
    split_ifs with h1'
    · rfl
    · exact absurd h1_cond h1'
  obtain ⟨hinv_mem2, hinv_eq⟩ := lintegral_enorm_sq_fourierInvHat_eq hgr_int hgr_mem2
  refine ⟨hgr_int, hgr_mem2, heq, ?_, ?_⟩
  · simpa only [funext heq] using hinv_mem2
  · simpa only [heq] using hinv_eq

private lemma weighted_rpow_fourierHat_mul_tanBessel_slice {n : ℕ} {ψ : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (α t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → ∀ {r : ℝ}, r < 0 →
        let E := C87.TangentialSpace (2 * n - 1)
        let μ := dbarMeasureE E
        ∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (α / 2)) ^ 2 *
            ‖fourierHat (fun x' => ψ (x', r) * TangentialBesselOp.tanBesselL2 t δ m f (x', r)) ξ‖ₑ ^ 2 ∂μ ≤
          ENNReal.ofReal C * ∫⁻ ζ : E,
            ‖TangentialBesselOp.tanRegSymbol (t + α) δ m ζ * fourierHat (fun z' => f (z', r)) ζ‖ₑ ^ 2 ∂μ := by
  obtain ⟨I_ψ, hI_nonneg, hI_le⟩ := uniform_slice_weighted_fourierHat_L1_bound hψ_cd hψ_cs |α|
  let C_K : ℝ := 2 ^ (|α| / 2) * I_ψ
  refine ⟨C_K ^ 2, sq_nonneg _, fun {δ} hδ {f} hf {r} hr => ?_⟩
  let E := C87.TangentialSpace (2 * n - 1)
  let μ := dbarMeasureE E
  obtain ⟨hcd_f, hcs_f⟩ := hf.2 r hr
  obtain ⟨hgr_int, _, heq_inv, _, _⟩ := tanBesselL2_slice_props hf hδ m hm r hr
  let gr : E → ℂ := fun ζ => TangentialBesselOp.tanRegSymbol t δ m ζ * fourierHat (fun z' => f (z', r)) ζ
  obtain ⟨hu_int, _, _, _, hconv, _, _⟩ := fourierHat_mul_fourierInvHat_eq_conv hψ_cd hψ_cs r hgr_int
  have hψr_cd : ContDiff ℝ ∞ (fun z' : E => ψ (z', r)) := hψ_cd.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨R, hR⟩ := (hψ_cs.image continuous_fst).isBounded.subset_closedBall (0 : E)
  have hψr_cs : HasCompactSupport (fun z' : E => ψ (z', r)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' => ?_
    exact hR ⟨(x', r), subset_tsupport ψ hx', rfl⟩
  have hψr_hat_int : Integrable (fourierHat (fun z' : E => ψ (z', r))) μ :=
    integrable_fourierHat_of_smooth_compact hψr_cd hψr_cs
  have hψr_hat_cont : Continuous (fourierHat (fun z' : E => ψ (z', r))) :=
    continuous_fourierHat (integrable_of_contDiff_hasCompactSupport hψr_cd hψr_cs)
  let K : E → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (2 ^ (|α| / 2) * (1 + ‖u‖ ^ 2) ^ (|α| / 2)) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ
  let hfn : E → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (α / 2)) *
      ‖fourierHat (fun x' => ψ (x', r) * TangentialBesselOp.tanBesselL2 t δ m f (x', r)) ξ‖ₑ
  let gfn : E → ℝ≥0∞ := fun ζ =>
    ‖TangentialBesselOp.tanRegSymbol (t + α) δ m ζ * fourierHat (fun z' => f (z', r)) ζ‖ₑ
  have hKm : Measurable K :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))))).measurable.mul hψr_hat_cont.enorm.measurable
  have hgm : Measurable gfn :=
    ((TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (t + α) hδ.le m).1.continuous.mul
      (continuous_fourierHat (integrable_of_contDiff_hasCompactSupport hcd_f hcs_f))).enorm.measurable
  have hK_bnd : ∫⁻ u : E, K u ∂μ ≤ ENNReal.ofReal C_K := by
    calc ∫⁻ u : E, K u ∂μ
        = ENNReal.ofReal (2 ^ (|α| / 2)) * ∫⁻ u : E,
            ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ (|α| / 2)) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ ∂μ := by
          have heqK : K = fun u => ENNReal.ofReal (2 ^ (|α| / 2)) *
              (ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ (|α| / 2)) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ) := by
            ext u; dsimp [K]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          rw [heqK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ (|α| / 2)) * ENNReal.ofReal I_ψ := by gcongr; exact hI_le r
      _ = ENNReal.ofReal C_K := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hh_le : ∀ ξ : E, hfn ξ ≤ ∫⁻ ζ : E, K (ξ - ζ) * gfn ζ ∂μ := fun ξ => by
    have heq_u : (fun x' => ψ (x', r) * TangentialBesselOp.tanBesselL2 t δ m f (x', r)) =
        fun x' => ψ (x', r) * fourierInvHat gr x' := funext fun x' => by rw [heq_inv x']
    dsimp [hfn]
    rw [heq_u, hconv ξ]
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (α / 2)) * ‖∫ ζ : E, fourierHat (fun z' => ψ (z', r)) (ξ - ζ) * gr ζ ∂μ‖ₑ
        ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (α / 2)) *
            ∫⁻ ζ : E, ‖fourierHat (fun z' => ψ (z', r)) (ξ - ζ) * gr ζ‖ₑ ∂μ := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (α / 2)) *
            (‖fourierHat (fun z' : E => ψ (z', r)) (ξ - ζ)‖ₑ * ‖gr ζ‖ₑ) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun ζ => ?_; rw [enorm_mul]
      _ ≤ ∫⁻ ζ : E, K (ξ - ζ) * gfn ζ ∂μ := by
          refine lintegral_mono fun ζ => ?_
          have hp := rpow_one_add_norm_sq_peetre α ξ ζ
          have hp_en : ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (α / 2)) ≤
              ENNReal.ofReal (2 ^ (|α| / 2) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|α| / 2)) *
                ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (α / 2)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal hp
          have hsym_eq : ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (α / 2)) * ‖gr ζ‖ₑ = gfn ζ := by
            dsimp [gr, gfn]
            have h1 : TangentialBesselOp.tanRegSymbol (t + α) δ m ζ =
                ((1 + ‖ζ‖ ^ 2) ^ (α / 2) : ℝ) * TangentialBesselOp.tanRegSymbol t δ m ζ := by
              rw [tanRegSymbol_eq_rpow_mul (t + α) t δ m ζ]; simp [add_sub_cancel_left]
            conv_rhs =>
              rw [h1, mul_assoc, enorm_mul, ← ofReal_norm, Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
          calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (α / 2)) * (‖fourierHat (fun z' => ψ (z', r)) (ξ - ζ)‖ₑ * ‖gr ζ‖ₑ)
              ≤ (ENNReal.ofReal (2 ^ (|α| / 2) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|α| / 2)) *
                  ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (α / 2))) *
                  (‖fourierHat (fun z' => ψ (z', r)) (ξ - ζ)‖ₑ * ‖gr ζ‖ₑ) := by gcongr
            _ = (ENNReal.ofReal (2 ^ (|α| / 2) * (1 + ‖ξ - ζ‖ ^ 2) ^ (|α| / 2)) *
                  ‖fourierHat (fun z' => ψ (z', r)) (ξ - ζ)‖ₑ) *
                  (ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ (α / 2)) * ‖gr ζ‖ₑ) := by ring
            _ = K (ξ - ζ) * gfn ζ := by rw [hsym_eq]
  have hsch := schur_lintegral_sq_le hKm hgm (mul_nonneg (by positivity) hI_nonneg) hK_bnd hh_le
  refine (le_of_eq ?_).trans hsch
  refine lintegral_congr fun ξ => ?_
  dsimp [hfn]; rw [mul_pow]

private lemma lintegral_halfSpace_eq_slice {n : ℕ} {F : C87.ChartSpace n → ℝ≥0∞}
    (hF : AEMeasurable F (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, F y ∂volume =
      ∫⁻ r in Set.Iio (0 : ℝ), ∫⁻ x' : C87.TangentialSpace (2 * n - 1), F (x', r) ∂volume ∂volume := by
  have hhs : C83.W9.HalfSpaceOpen n = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C83.W9.HalfSpaceOpen]
  have hvol : (volume.restrict (C83.W9.HalfSpaceOpen n) : Measure (C87.ChartSpace n)) =
      (volume : Measure (C87.TangentialSpace (2 * n - 1))).prod (volume.restrict (Set.Iio (0 : ℝ))) := by
    rw [hhs, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hvol] at hF ⊢
  exact lintegral_prod_symm F hF

private lemma setIntegral_halfSpace_eq_slice {n : ℕ} {F : C87.ChartSpace n → ℂ}
    (hF : IntegrableOn F (C83.W9.HalfSpaceOpen n) volume) :
    ∫ y in C83.W9.HalfSpaceOpen n, F y ∂volume =
      ∫ r in Set.Iio (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1), F (x', r) ∂volume ∂volume := by
  have hhs : C83.W9.HalfSpaceOpen n = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C83.W9.HalfSpaceOpen]
  have hvol : (volume.restrict (C83.W9.HalfSpaceOpen n) : Measure (C87.ChartSpace n)) =
      (volume : Measure (C87.TangentialSpace (2 * n - 1))).prod (volume.restrict (Set.Iio (0 : ℝ))) := by
    rw [hhs, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  change ∫ y, F y ∂(volume.restrict (C83.W9.HalfSpaceOpen n)) = _
  rw [hvol]
  exact integral_prod_symm F (by rw [← hvol]; exact hF)

private lemma tanBesselL2_slice_mul_le {n : ℕ} {ψ : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → ∀ {r : ℝ}, r < 0 →
        ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
          ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * f z) (x', r)‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal C * ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
            ‖TangentialBesselOp.tanBesselL2 t δ m f (x', r)‖ₑ ^ 2 ∂volume := by
  let E := C87.TangentialSpace (2 * n - 1)
  let μ := dbarMeasureE E
  let ex : ℝ := |t| / 2 + (m : ℝ)
  obtain ⟨I_ψ, hI_nonneg, hI_le⟩ := uniform_slice_weighted_fourierHat_L1_bound hψ_cd hψ_cs (2 * ex)
  let C_K : ℝ := 2 ^ ex * I_ψ
  refine ⟨C_K ^ 2, sq_nonneg _, fun {δ} hδ {f} hf {r} hr => ?_⟩
  have hpf : SliceCCInfOnHalfSpace (fun z => ψ z * f z) := by
    refine ⟨?_, fun s hs => ?_⟩
    · have heq : (fun w : C87.ChartSpace n => if w.2 < 0 then ψ w * f w else 0) =
          fun w => ψ w * (if w.2 < 0 then f w else 0) := by
        ext w; split_ifs <;> simp
      rw [heq]; exact hψ_cd.continuous.aestronglyMeasurable.mul hf.1
    · obtain ⟨hcd, hcs⟩ := hf.2 s hs
      exact ⟨(hψ_cd.comp (contDiff_id.prodMk contDiff_const)).mul hcd, hcs.mul_left⟩
  obtain ⟨_, _, _, _, hL_eq⟩ := tanBesselL2_slice_props hpf hδ m hm r hr
  obtain ⟨_, _, _, _, hR_eq⟩ := tanBesselL2_slice_props hf hδ m hm r hr
  rw [hL_eq, hR_eq]
  obtain ⟨hcd_f, hcs_f⟩ := hf.2 r hr
  have hfr_int : Integrable (fun x' : E => f (x', r)) volume :=
    integrable_of_contDiff_hasCompactSupport hcd_f hcs_f
  have hfr_hat_int : Integrable (fourierHat (fun x' : E => f (x', r))) μ :=
    integrable_fourierHat_of_smooth_compact hcd_f hcs_f
  obtain ⟨_, _, _, _, hconv, _, _⟩ := fourierHat_mul_fourierInvHat_eq_conv hψ_cd hψ_cs r hfr_hat_int
  have hinv_fr : ∀ x' : E, fourierInvHat (fourierHat (fun z' : E => f (z', r))) x' = f (x', r) :=
    fun x' => fourierInvHat_fourierHat_eq_of_smooth_compact hcd_f hcs_f x'
  have hconv' : ∀ ξ : E, fourierHat (fun x' : E => ψ (x', r) * f (x', r)) ξ =
      ∫ ζ : E, fourierHat (fun z' : E => ψ (z', r)) (ξ - ζ) * fourierHat (fun z' : E => f (z', r)) ζ ∂μ := by
    intro ξ
    have heq : (fun x' : E => ψ (x', r) * f (x', r)) =
        fun x' : E => ψ (x', r) * fourierInvHat (fourierHat (fun z' : E => f (z', r))) x' :=
      funext fun x' => by rw [hinv_fr x']
    rw [heq]; exact hconv ξ
  have hψr_cd : ContDiff ℝ ∞ (fun z' : E => ψ (z', r)) := hψ_cd.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨R, hR⟩ := (hψ_cs.image continuous_fst).isBounded.subset_closedBall (0 : E)
  have hψr_cs : HasCompactSupport (fun z' : E => ψ (z', r)) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' => ?_
    exact hR ⟨(x', r), subset_tsupport ψ hx', rfl⟩
  have hψr_hat_cont : Continuous (fourierHat (fun z' : E => ψ (z', r))) :=
    continuous_fourierHat (integrable_of_contDiff_hasCompactSupport hψr_cd hψr_cs)
  let K : E → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (2 ^ ex * (1 + ‖u‖ ^ 2) ^ ex) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ
  let hfn : E → ℝ≥0∞ := fun ξ =>
    ‖TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' : E => ψ (x', r) * f (x', r)) ξ‖ₑ
  let gfn : E → ℝ≥0∞ := fun ζ =>
    ‖TangentialBesselOp.tanRegSymbol t δ m ζ * fourierHat (fun z' : E => f (z', r)) ζ‖ₑ
  have hKm : Measurable K :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))))).measurable.mul hψr_hat_cont.enorm.measurable
  have hgm : Measurable gfn :=
    ((TangentialBesselOp.hasTemperateGrowth_tanRegSymbol t hδ.le m).1.continuous.mul
      (continuous_fourierHat hfr_int)).enorm.measurable
  have hK_bnd : ∫⁻ u : E, K u ∂μ ≤ ENNReal.ofReal C_K := by
    calc ∫⁻ u : E, K u ∂μ
        = ENNReal.ofReal (2 ^ ex) * ∫⁻ u : E,
            ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ ((2 * ex) / 2)) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ ∂μ := by
          have heqK : K = fun u => ENNReal.ofReal (2 ^ ex) *
              (ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ ((2 * ex) / 2)) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ) := by
            ext u; dsimp [K]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
          rw [heqK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ ex) * ENNReal.ofReal I_ψ := by gcongr; exact hI_le r
      _ = ENNReal.ofReal C_K := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hh_le : ∀ ξ : E, hfn ξ ≤ ∫⁻ ζ : E, K (ξ - ζ) * gfn ζ ∂μ := fun ξ => by
    dsimp [hfn]
    rw [enorm_mul, hconv' ξ]
    calc ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ₑ *
            ‖∫ ζ : E, fourierHat (fun z' : E => ψ (z', r)) (ξ - ζ) * fourierHat (fun z' : E => f (z', r)) ζ ∂μ‖ₑ
        ≤ ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ₑ *
            ∫⁻ ζ : E, ‖fourierHat (fun z' : E => ψ (z', r)) (ξ - ζ) * fourierHat (fun z' : E => f (z', r)) ζ‖ₑ ∂μ := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ ζ : E, ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ₑ *
            (‖fourierHat (fun z' : E => ψ (z', r)) (ξ - ζ)‖ₑ * ‖fourierHat (fun z' : E => f (z', r)) ζ‖ₑ) ∂μ := by
          rw [← lintegral_const_mul' _ _ enorm_ne_top]
          refine lintegral_congr fun ζ => ?_; rw [enorm_mul]
      _ ≤ ∫⁻ ζ : E, K (ξ - ζ) * gfn ζ ∂μ := by
          refine lintegral_mono fun ζ => ?_
          have hp := tanRegSymbol_peetre_le (d := 2 * n - 1) t m hδ.le ξ ζ
          have hp_en : ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ₑ ≤
              ENNReal.ofReal (2 ^ ex * (1 + ‖ξ - ζ‖ ^ 2) ^ ex) * ‖TangentialBesselOp.tanRegSymbol t δ m ζ‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal (by simpa [ex] using hp)
          calc ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ₑ *
                  (‖fourierHat (fun z' : E => ψ (z', r)) (ξ - ζ)‖ₑ * ‖fourierHat (fun z' : E => f (z', r)) ζ‖ₑ)
              ≤ (ENNReal.ofReal (2 ^ ex * (1 + ‖ξ - ζ‖ ^ 2) ^ ex) * ‖TangentialBesselOp.tanRegSymbol t δ m ζ‖ₑ) *
                  (‖fourierHat (fun z' : E => ψ (z', r)) (ξ - ζ)‖ₑ * ‖fourierHat (fun z' : E => f (z', r)) ζ‖ₑ) := by
                gcongr
            _ = K (ξ - ζ) * gfn ζ := by
                dsimp [K, gfn]; rw [enorm_mul]; ring
  exact schur_lintegral_sq_le hKm hgm (mul_nonneg (by positivity) hI_nonneg) hK_bnd hh_le

private lemma tanBesselL2_slice_comm_le {n : ℕ} {a : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → ∀ {r : ℝ}, r < 0 →
        ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
          ‖a (x', r) * TangentialBesselOp.tanBesselL2 t δ m f (x', r) -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * f z) (x', r)‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal C * ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
            ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m f (x', r)‖ₑ ^ 2 ∂volume := by
  let E := C87.TangentialSpace (2 * n - 1)
  let μ := dbarMeasureE E
  let ex : ℝ := |t - 1| / 2 + (m : ℝ)
  let c₀ : ℝ := (|t| + 2 * (m : ℝ)) * 2 ^ ex
  obtain ⟨I_a, hI_nonneg, hI_le⟩ := uniform_slice_weighted_fourierHat_L1_bound ha_cd ha_cs (2 * ex + 1)
  let C_K : ℝ := c₀ * I_a
  refine ⟨C_K ^ 2, sq_nonneg _, fun {δ} hδ {f} hf {r} hr => ?_⟩
  have haf : SliceCCInfOnHalfSpace (fun z => a z * f z) := by
    refine ⟨?_, fun s hs => ?_⟩
    · have heq : (fun w : C87.ChartSpace n => if w.2 < 0 then a w * f w else 0) =
          fun w => a w * (if w.2 < 0 then f w else 0) := by
        ext w; split_ifs <;> simp
      rw [heq]; exact ha_cd.continuous.aestronglyMeasurable.mul hf.1
    · obtain ⟨hcd, hcs⟩ := hf.2 s hs
      exact ⟨(ha_cd.comp (contDiff_id.prodMk contDiff_const)).mul hcd, hcs.mul_left⟩
  obtain ⟨hgr_int, _, heq_T1, _, _⟩ := tanBesselL2_slice_props hf hδ m hm r hr
  obtain ⟨hg2_int, hg2_mem2, heq_T2, _, _⟩ := tanBesselL2_slice_props haf hδ m hm r hr
  obtain ⟨hgr1_int, hgr1_mem2, _, _, hR_eq⟩ := tanBesselL2_slice_props (t := t - 1) hf hδ m (by linarith) r hr
  rw [hR_eq]
  obtain ⟨hcd_f, hcs_f⟩ := hf.2 r hr
  have hfr_int : Integrable (fun x' : E => f (x', r)) volume :=
    integrable_of_contDiff_hasCompactSupport hcd_f hcs_f
  have hfr_hat_int : Integrable (fourierHat (fun x' : E => f (x', r))) μ :=
    integrable_fourierHat_of_smooth_compact hcd_f hcs_f
  obtain ⟨hu₁_int, hu₁_mem2, _, _, hconv₁, hu₁_hat_int, hinv_u₁⟩ :=
    fourierHat_mul_fourierInvHat_eq_conv ha_cd ha_cs r hgr_int
  obtain ⟨_, _, _, _, hconv_af, _, _⟩ :=
    fourierHat_mul_fourierInvHat_eq_conv ha_cd ha_cs r hfr_hat_int
  let u₁ : E → ℂ := fun x' => a (x', r) * TangentialBesselOp.tanBesselL2 t δ m f (x', r)
  let u₂ : E → ℂ := fun x' => TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * f z) (x', r)
  let D : E → ℂ := fun ξ =>
    fourierHat u₁ ξ - TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun z' => a (z', r) * f (z', r)) ξ
  have hu₁_eq : u₁ = fun x' => a (x', r) * fourierInvHat (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
      fourierHat (fun z' => f (z', r)) ξ) x' := funext fun x' => by simp [u₁, heq_T1 x']
  have hu₁_hat_int' : Integrable (fourierHat u₁) μ := by rw [hu₁_eq]; exact hu₁_hat_int
  have hD_int : Integrable D μ := hu₁_hat_int'.sub hg2_int
  have hsub_inv : ∀ x' : E, u₁ x' - u₂ x' = fourierInvHat D x' := fun x' => by
    have h1 : u₁ x' = fourierInvHat (fourierHat u₁) x' := by rw [hu₁_eq]; exact (hinv_u₁ x').symm
    have h2 : u₂ x' = fourierInvHat (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
        fourierHat (fun z' => a (z', r) * f (z', r)) ξ) x' := heq_T2 x'
    rw [h1, h2]
    unfold fourierInvHat
    have h1m : Integrable (fun ξ : E => Complex.exp (Complex.I * ↑(inner ℝ x' ξ)) * fourierHat u₁ ξ) μ := by
      refine Integrable.mono' hu₁_hat_int'.norm
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          hu₁_hat_int'.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [norm_mul, show (Complex.I * ↑(inner ℝ x' ξ)) = ↑(inner ℝ x' ξ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2m : Integrable (fun ξ : E => Complex.exp (Complex.I * ↑(inner ℝ x' ξ)) *
        (TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun z' => a (z', r) * f (z', r)) ξ)) μ := by
      refine Integrable.mono' hg2_int.norm
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul hg2_int.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [norm_mul, show (Complex.I * ↑(inner ℝ x' ξ)) = ↑(inner ℝ x' ξ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (integral_sub h1m h2m).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
    simp only [D, mul_sub]
  have hD_conv : ∀ ξ : E, D ξ = ∫ ζ : E, fourierHat (fun z' => a (z', r)) (ξ - ζ) *
      (TangentialBesselOp.tanRegSymbol t δ m ζ - TangentialBesselOp.tanRegSymbol t δ m ξ) *
      fourierHat (fun z' => f (z', r)) ζ ∂μ := by
    intro ξ
    have hu₁_hat : fourierHat u₁ ξ =
        ∫ ζ : E, fourierHat (fun z' => a (z', r)) (ξ - ζ) *
          (TangentialBesselOp.tanRegSymbol t δ m ζ * fourierHat (fun z' => f (z', r)) ζ) ∂μ := by
      rw [hu₁_eq]; exact hconv₁ ξ
    have haf_hat : fourierHat (fun z' => a (z', r) * f (z', r)) ξ =
        ∫ ζ : E, fourierHat (fun z' => a (z', r)) (ξ - ζ) * fourierHat (fun z' => f (z', r)) ζ ∂μ := by
      have heq_af : (fun z' : E => a (z', r) * f (z', r)) =
          fun z' : E => a (z', r) * fourierInvHat (fourierHat (fun w' => f (w', r))) z' :=
        funext fun z' => by rw [fourierInvHat_fourierHat_eq_of_smooth_compact hcd_f hcs_f z']
      rw [heq_af]; exact hconv_af ξ
    have har_cd : ContDiff ℝ ∞ (fun z' : E => a (z', r)) := ha_cd.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨Ra, hRa⟩ := (ha_cs.image continuous_fst).isBounded.subset_closedBall (0 : E)
    have har_cs : HasCompactSupport (fun z' : E => a (z', r)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 Ra) fun x' hx' =>
        hRa ⟨(x', r), subset_tsupport a hx', rfl⟩
    have har_hat_cont : Continuous (fourierHat (fun z' : E => a (z', r))) :=
      continuous_fourierHat (integrable_of_contDiff_hasCompactSupport har_cd har_cs)
    have har_hat_int : Integrable (fourierHat (fun z' : E => a (z', r))) μ :=
      integrable_fourierHat_of_smooth_compact har_cd har_cs
    have hfr_bnd : ∃ B : ℝ, 0 ≤ B ∧ ∀ ζ : E, ‖fourierHat (fun z' => f (z', r)) ζ‖ ≤ B :=
      ⟨∫ z' : E, ‖f (z', r)‖ ∂volume, integral_nonneg fun _ => norm_nonneg _, fun ζ => by
        unfold fourierHat
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
        filter_upwards with z'
        rw [norm_mul, show (-Complex.I * ↑(inner ℝ z' ζ)) = ↑(-inner ℝ z' ζ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]⟩
    obtain ⟨Bf, hBf_nonneg, hBf_le⟩ := hfr_bnd
    have hint1 : Integrable (fun ζ : E => fourierHat (fun z' => a (z', r)) (ξ - ζ) *
        (TangentialBesselOp.tanRegSymbol t δ m ζ * fourierHat (fun z' => f (z', r)) ζ)) μ := by
      have har_shift : Integrable (fun ζ : E => ‖fourierHat (fun z' => a (z', r)) (ξ - ζ)‖) μ :=
        har_hat_int.norm.comp_sub_left ξ
      refine Integrable.mono' (har_shift.mul_const (δ⁻¹ ^ m * Bf))
        ((har_hat_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hgr_int.aestronglyMeasurable) ?_
      filter_upwards with ζ
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (tanRegSymbol_norm_le_inv hm hδ ζ) (hBf_le ζ) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    have hint2 : Integrable (fun ζ : E => TangentialBesselOp.tanRegSymbol t δ m ξ *
        (fourierHat (fun z' => a (z', r)) (ξ - ζ) * fourierHat (fun z' => f (z', r)) ζ)) μ := by
      have har_shift : Integrable (fun ζ : E => ‖fourierHat (fun z' => a (z', r)) (ξ - ζ)‖) μ :=
        har_hat_int.norm.comp_sub_left ξ
      refine Integrable.mono' ((har_shift.mul_const Bf).const_mul ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖)
        (aestronglyMeasurable_const.mul ((har_hat_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (continuous_fourierHat hfr_int).aestronglyMeasurable)) ?_
      filter_upwards with ζ
      rw [norm_mul, norm_mul]
      gcongr
      exact hBf_le ζ
    have hsub := integral_sub hint1 hint2
    have hD_eq : D ξ = fourierHat u₁ ξ - TangentialBesselOp.tanRegSymbol t δ m ξ *
        fourierHat (fun z' => a (z', r) * f (z', r)) ξ := rfl
    rw [hD_eq, hu₁_hat, haf_hat, ← integral_const_mul, ← hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    ring
  have har_cd : ContDiff ℝ ∞ (fun z' : E => a (z', r)) := ha_cd.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨Ra, hRa⟩ := (ha_cs.image continuous_fst).isBounded.subset_closedBall (0 : E)
  have har_cs : HasCompactSupport (fun z' : E => a (z', r)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 Ra) fun x' hx' =>
      hRa ⟨(x', r), subset_tsupport a hx', rfl⟩
  have har_hat_cont : Continuous (fourierHat (fun z' : E => a (z', r))) :=
    continuous_fourierHat (integrable_of_contDiff_hasCompactSupport har_cd har_cs)
  let K : E → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (c₀ * (1 + ‖u‖ ^ 2) ^ ((2 * ex + 1) / 2)) * ‖fourierHat (fun z' : E => a (z', r)) u‖ₑ
  let hfn : E → ℝ≥0∞ := fun ξ => ‖D ξ‖ₑ
  let gfn : E → ℝ≥0∞ := fun ζ =>
    ‖TangentialBesselOp.tanRegSymbol (t - 1) δ m ζ * fourierHat (fun z' => f (z', r)) ζ‖ₑ
  have hKm : Measurable K :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))))).measurable.mul har_hat_cont.enorm.measurable
  have hgm : Measurable gfn :=
    ((TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (t - 1) hδ.le m).1.continuous.mul
      (continuous_fourierHat hfr_int)).enorm.measurable
  have hK_bnd : ∫⁻ u : E, K u ∂μ ≤ ENNReal.ofReal C_K := by
    calc ∫⁻ u : E, K u ∂μ
        = ENNReal.ofReal c₀ * ∫⁻ u : E,
            ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ ((2 * ex + 1) / 2)) * ‖fourierHat (fun z' : E => a (z', r)) u‖ₑ ∂μ := by
          have heqK : K = fun u => ENNReal.ofReal c₀ *
              (ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ ((2 * ex + 1) / 2)) * ‖fourierHat (fun z' : E => a (z', r)) u‖ₑ) := by
            ext u; dsimp [K]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          rw [heqK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal I_a := by gcongr; exact hI_le r
      _ = ENNReal.ofReal C_K := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hh_le : ∀ ξ : E, hfn ξ ≤ ∫⁻ ζ : E, K (ξ - ζ) * gfn ζ ∂μ := fun ξ => by
    dsimp [hfn]
    rw [hD_conv ξ]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun ζ => ?_)
    rw [enorm_mul, enorm_mul]
    have hdiff := CommutatorSymbol.tanRegSymbol_diff_bound (d := 2 * n - 1) t m hδ.le ξ ζ
    have hdiff' : ‖TangentialBesselOp.tanRegSymbol t δ m ζ - TangentialBesselOp.tanRegSymbol t δ m ξ‖ ≤
        c₀ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((2 * ex + 1) / 2) * ‖TangentialBesselOp.tanRegSymbol (t - 1) δ m ζ‖ := by
      have h1 : ‖ξ - ζ‖ ≤ (1 + ‖ξ - ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        calc ‖ξ - ζ‖ = Real.sqrt (‖ξ - ζ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt (1 + ‖ξ - ζ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = (1 + ‖ξ - ζ‖ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have hpow : ‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ex ≤ (1 + ‖ξ - ζ‖ ^ 2) ^ ((2 * ex + 1) / 2) := by
        calc ‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ex
            ≤ (1 + ‖ξ - ζ‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ - ζ‖ ^ 2) ^ ex := by gcongr
          _ = (1 + ‖ξ - ζ‖ ^ 2) ^ ((2 * ex + 1) / 2) := by
              rw [← Real.rpow_add (by positivity)]; congr 1; ring
      rw [norm_sub_rev]
      calc ‖TangentialBesselOp.tanRegSymbol t δ m ξ - TangentialBesselOp.tanRegSymbol t δ m ζ‖
          ≤ c₀ * ‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ex *
              ‖TangentialBesselOp.tanRegSymbol (t - 1) δ m ζ‖ := by simpa [c₀, ex] using hdiff
        _ = c₀ * (‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ ex) *
              ‖TangentialBesselOp.tanRegSymbol (t - 1) δ m ζ‖ := by ring
        _ ≤ c₀ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((2 * ex + 1) / 2) *
              ‖TangentialBesselOp.tanRegSymbol (t - 1) δ m ζ‖ := by gcongr
    have hdiff_en : ‖TangentialBesselOp.tanRegSymbol t δ m ζ - TangentialBesselOp.tanRegSymbol t δ m ξ‖ₑ ≤
        ENNReal.ofReal (c₀ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((2 * ex + 1) / 2)) *
          ‖TangentialBesselOp.tanRegSymbol (t - 1) δ m ζ‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hdiff'
    calc ‖fourierHat (fun z' => a (z', r)) (ξ - ζ)‖ₑ *
            ‖TangentialBesselOp.tanRegSymbol t δ m ζ - TangentialBesselOp.tanRegSymbol t δ m ξ‖ₑ *
            ‖fourierHat (fun z' => f (z', r)) ζ‖ₑ
        ≤ ‖fourierHat (fun z' => a (z', r)) (ξ - ζ)‖ₑ *
            (ENNReal.ofReal (c₀ * (1 + ‖ξ - ζ‖ ^ 2) ^ ((2 * ex + 1) / 2)) *
              ‖TangentialBesselOp.tanRegSymbol (t - 1) δ m ζ‖ₑ) *
            ‖fourierHat (fun z' => f (z', r)) ζ‖ₑ := by gcongr
      _ = K (ξ - ζ) * gfn ζ := by
          dsimp [K, gfn]; rw [enorm_mul]; ring
  have hsch := schur_lintegral_sq_le hKm hgm (mul_nonneg (by positivity) hI_nonneg) hK_bnd hh_le
  have hD_mem2 : MemLp D 2 μ := by
    rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hD_int.aestronglyMeasurable]
    have heq_sq : (fun ξ : E => ‖D ξ‖ₑ ^ ((2 : ℝ≥0∞).toReal)) = fun ξ => hfn ξ ^ 2 := by
      ext ξ; simp [hfn]
    rw [heq_sq]
    refine hsch.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      hgr1_int.aestronglyMeasurable).mp hgr1_mem2.eLpNorm_lt_top
    simpa [gfn, enorm_mul] using h2
  obtain ⟨_, hD_inv⟩ := lintegral_enorm_sq_fourierInvHat_eq hD_int hD_mem2
  have hL_eq : ∫⁻ x' : E, ‖u₁ x' - u₂ x'‖ₑ ^ 2 ∂volume = ∫⁻ ξ : E, ‖D ξ‖ₑ ^ 2 ∂μ := by
    simp only [hsub_inv]; exact hD_inv
  rw [show (fun x' : E => ‖a (x', r) * TangentialBesselOp.tanBesselL2 t δ m f (x', r) -
      TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * f z) (x', r)‖ₑ ^ 2) =
      fun x' => ‖u₁ x' - u₂ x'‖ₑ ^ 2 from rfl, hL_eq]
  exact hsch

private lemma inner_halfSpace_ratio_mul_slice {n : ℕ} (r_prev s : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ))
    (ψ : C87.ChartSpace n → ℂ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {F G : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → SliceCCInfOnHalfSpace G → s ≤ (2 * m : ℝ) →
        ∀ {r : ℝ}, r < 0 →
          let E := C87.TangentialSpace (2 * n - 1)
          let μ := dbarMeasureE E
          ‖∫ x' : E, F (x', r) * starRingEnd ℂ (ψ (x', r) * TangentialBesselOp.tanBesselL2 s δ m G (x', r)) ∂volume‖ₑ ≤
            (∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F (x', r)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
              (ENNReal.ofReal C * ∫⁻ η : E,
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ^ 2 *
                  ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let μ := dbarMeasureE E
  let ex : ℝ := |r_prev| / 2 + (m : ℝ)
  obtain ⟨I_ψ, hI_nonneg, hI_le⟩ := uniform_slice_weighted_fourierHat_L1_bound hψ_cd hψ_cs (2 * ex)
  let C_K : ℝ := 2 ^ ex * I_ψ
  refine ⟨C_K ^ 2, sq_nonneg _, fun {δ} hδ {F} {G} hF hG hsm {r} hr => ?_⟩
  obtain ⟨hF_cd, hF_cs⟩ := hF.2 r hr
  obtain ⟨hG_cd, hG_cs⟩ := hG.2 r hr
  have hFr_int : Integrable (fun x' : E => F (x', r)) volume := integrable_of_contDiff_hasCompactSupport hF_cd hF_cs
  have hFr_mem2 : MemLp (fun x' : E => F (x', r)) 2 volume := memLp_two_of_contDiff_hasCompactSupport hF_cd hF_cs
  obtain ⟨hGs_int, _, heq_Gs, _, _⟩ := tanBesselL2_slice_props hG hδ m hsm r hr
  obtain ⟨hV_int, hV_mem2, _, _, hconv_V, _, _⟩ := fourierHat_mul_fourierInvHat_eq_conv hψ_cd hψ_cs r hGs_int
  let V : E → ℂ := fun x' => ψ (x', r) * TangentialBesselOp.tanBesselL2 s δ m G (x', r)
  have hV_eq : V = fun x' => ψ (x', r) * fourierInvHat (fun η => TangentialBesselOp.tanRegSymbol s δ m η *
      fourierHat (fun z' => G (z', r)) η) x' := funext fun x' => by simp [V, heq_Gs x']
  have hplan : ∫ x' : E, F (x', r) * starRingEnd ℂ (V x') ∂volume =
      ∫ ξ : E, fourierHat (fun x' => F (x', r)) ξ * starRingEnd ℂ (fourierHat V ξ) ∂μ :=
    plancherel_inner_of_integrable hFr_int hFr_mem2 (by rw [hV_eq]; exact hV_int) (by rw [hV_eq]; exact hV_mem2)
  have hsplit : ∀ ξ : E,
      fourierHat (fun x' => F (x', r)) ξ * starRingEnd ℂ (fourierHat V ξ) =
        (TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ) *
          starRingEnd ℂ (fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ) := fun ξ => by
    have hpos_r : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by positivity
    have hreal : TangentialBesselOp.tanRegSymbol r_prev δ m ξ =
        (((1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
      unfold TangentialBesselOp.tanRegSymbol; norm_cast
    have hne : TangentialBesselOp.tanRegSymbol r_prev δ m ξ ≠ 0 := by rw [hreal]; exact Complex.ofReal_ne_zero.mpr hpos_r.ne'
    have hconj : starRingEnd ℂ (TangentialBesselOp.tanRegSymbol r_prev δ m ξ) =
        TangentialBesselOp.tanRegSymbol r_prev δ m ξ := by rw [hreal, Complex.conj_ofReal]
    rw [map_div₀, hconj]
    field_simp [hne]
  have h_pair : ‖∫ x' : E, F (x', r) * starRingEnd ℂ (V x') ∂volume‖ₑ ≤
      (∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ξ : E, ‖fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [hplan]
    simp_rw [hsplit]
    calc ‖∫ ξ : E, (TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ) *
            starRingEnd ℂ (fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ) ∂μ‖ₑ
        ≤ ∫⁻ ξ : E, ‖(TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ) *
            starRingEnd ℂ (fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ)‖ₑ ∂μ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ *
            ‖fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ∂μ := by
          refine lintegral_congr fun ξ => ?_
          rw [enorm_mul]
          congr 1
          rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
      _ ≤ (∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫⁻ ξ : E, ‖fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
          have ha : AEStronglyMeasurable (fun ξ : E => TangentialBesselOp.tanRegSymbol r_prev δ m ξ *
              fourierHat (fun x' => F (x', r)) ξ) μ :=
            ((TangentialBesselOp.hasTemperateGrowth_tanRegSymbol r_prev hδ.le m).1.continuous.mul
              (continuous_fourierHat hFr_int)).aestronglyMeasurable
          have hb : AEStronglyMeasurable (fun ξ : E => fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ) μ :=
            ((continuous_fourierHat (by rw [hV_eq]; exact hV_int)).div
              (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol r_prev hδ.le m).1.continuous
              (fun ξ => by
                have hpos_r : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by positivity
                have hreal : TangentialBesselOp.tanRegSymbol r_prev δ m ξ =
                    (((1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
                  unfold TangentialBesselOp.tanRegSymbol; norm_cast
                rw [hreal]; exact Complex.ofReal_ne_zero.mpr hpos_r.ne')).aestronglyMeasurable
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ ⟨by norm_num, by norm_num, by norm_num⟩ ha.enorm hb.enorm
      _ = _ := by simp only [ENNReal.rpow_two]
  have hF_norm : ∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ ^ 2 ∂μ =
      ∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F (x', r)‖ₑ ^ 2 ∂volume :=
    (tanBesselL2_slice_props hF hδ m hrp r hr).2.2.2.2.symm
  have hψr_cd : ContDiff ℝ ∞ (fun z' : E => ψ (z', r)) := hψ_cd.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨R, hR⟩ := (hψ_cs.image continuous_fst).isBounded.subset_closedBall (0 : E)
  have hψr_cs : HasCompactSupport (fun z' : E => ψ (z', r)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' =>
      hR ⟨(x', r), subset_tsupport ψ hx', rfl⟩
  have hψr_hat_cont : Continuous (fourierHat (fun z' : E => ψ (z', r))) :=
    continuous_fourierHat (integrable_of_contDiff_hasCompactSupport hψr_cd hψr_cs)
  let K : E → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (2 ^ ex * (1 + ‖u‖ ^ 2) ^ ex) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ
  let hfn : E → ℝ≥0∞ := fun ξ => ‖fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ
  let gfn : E → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) * ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ
  have hKm : Measurable K :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))))).measurable.mul hψr_hat_cont.enorm.measurable
  have hgm : Measurable gfn :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))))).measurable.mul
      (continuous_fourierHat (integrable_of_contDiff_hasCompactSupport hG_cd hG_cs)).enorm.measurable
  have hK_bnd : ∫⁻ u : E, K u ∂μ ≤ ENNReal.ofReal C_K := by
    calc ∫⁻ u : E, K u ∂μ
        = ENNReal.ofReal (2 ^ ex) * ∫⁻ u : E,
            ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ ((2 * ex) / 2)) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ ∂μ := by
          have heqK : K = fun u => ENNReal.ofReal (2 ^ ex) *
              (ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ ((2 * ex) / 2)) * ‖fourierHat (fun z' : E => ψ (z', r)) u‖ₑ) := by
            ext u; dsimp [K]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            ring_nf
          rw [heqK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (2 ^ ex) * ENNReal.ofReal I_ψ := by gcongr; exact hI_le r
      _ = ENNReal.ofReal C_K := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hh_le : ∀ ξ : E, hfn ξ ≤ ∫⁻ η : E, K (ξ - η) * gfn η ∂μ := fun ξ => by
    dsimp [hfn]
    have hV_hat : fourierHat V ξ =
        ∫ η : E, fourierHat (fun z' => ψ (z', r)) (ξ - η) *
          (TangentialBesselOp.tanRegSymbol s δ m η * fourierHat (fun z' => G (z', r)) η) ∂μ := by
      rw [hV_eq]; exact hconv_V ξ
    have hpos_r : 0 < ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ := by
      have h1 : TangentialBesselOp.tanRegSymbol r_prev δ m ξ =
          (((1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
        unfold TangentialBesselOp.tanRegSymbol; norm_cast
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      positivity
    rw [← ofReal_norm, norm_div, ENNReal.ofReal_div_of_pos hpos_r, ofReal_norm, ofReal_norm,
      div_eq_mul_inv, mul_comm, hV_hat]
    calc (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
            ‖∫ η : E, fourierHat (fun z' => ψ (z', r)) (ξ - η) *
              (TangentialBesselOp.tanRegSymbol s δ m η * fourierHat (fun z' => G (z', r)) η) ∂μ‖ₑ
        ≤ (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
            ∫⁻ η : E, ‖fourierHat (fun z' => ψ (z', r)) (ξ - η) *
              (TangentialBesselOp.tanRegSymbol s δ m η * fourierHat (fun z' => G (z', r)) η)‖ₑ ∂μ := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ η : E, (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
            (‖fourierHat (fun z' => ψ (z', r)) (ξ - η)‖ₑ *
              (‖TangentialBesselOp.tanRegSymbol s δ m η‖ₑ * ‖fourierHat (fun z' => G (z', r)) η‖ₑ)) ∂μ := by
          rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by
            have hpos_r : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by positivity
            have hreal : TangentialBesselOp.tanRegSymbol r_prev δ m ξ =
                (((1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
              unfold TangentialBesselOp.tanRegSymbol; norm_cast
            rw [hreal, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hpos_r.le]
            exact ENNReal.ofReal_pos.mpr hpos_r |>.ne'))]
          refine lintegral_congr fun η => ?_; rw [enorm_mul, enorm_mul]
      _ ≤ ∫⁻ η : E, K (ξ - η) * gfn η ∂μ := by
          refine lintegral_mono fun η => ?_
          have hpos_r' : 0 < ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ := hpos_r
          have hrat := tanRegSymbol_ratio_peetre_le (d := 2 * n - 1) s r_prev m hδ ξ η
          have hrat_en : (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
                ‖TangentialBesselOp.tanRegSymbol s δ m η‖ₑ ≤
              ENNReal.ofReal (2 ^ ex * (1 + ‖ξ - η‖ ^ 2) ^ ex) *
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos_r',
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_r'.le),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_eq_div]
            simpa [ex, mul_assoc] using hrat
          calc (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
                  (‖fourierHat (fun z' => ψ (z', r)) (ξ - η)‖ₑ *
                    (‖TangentialBesselOp.tanRegSymbol s δ m η‖ₑ * ‖fourierHat (fun z' => G (z', r)) η‖ₑ))
              = ((‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ * ‖TangentialBesselOp.tanRegSymbol s δ m η‖ₑ) *
                  ‖fourierHat (fun z' => ψ (z', r)) (ξ - η)‖ₑ * ‖fourierHat (fun z' => G (z', r)) η‖ₑ := by ring
            _ ≤ (ENNReal.ofReal (2 ^ ex * (1 + ‖ξ - η‖ ^ 2) ^ ex) *
                    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2))) *
                  ‖fourierHat (fun z' => ψ (z', r)) (ξ - η)‖ₑ * ‖fourierHat (fun z' => G (z', r)) η‖ₑ := by gcongr
            _ = K (ξ - η) * gfn η := by dsimp [K, gfn]; ring
  have hsch := schur_lintegral_sq_le hKm hgm (mul_nonneg (by positivity) hI_nonneg) hK_bnd hh_le
  have hG_bnd : ∫⁻ ξ : E, ‖fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (C_K ^ 2) * ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ^ 2 *
        ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ := by
    refine hsch.trans_eq ?_
    congr 1
    refine lintegral_congr fun η => ?_
    dsimp [gfn]; rw [mul_pow]
  calc ‖∫ x' : E, F (x', r) * starRingEnd ℂ (V x') ∂volume‖ₑ
      ≤ (∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ ξ : E, ‖fourierHat V ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := h_pair
    _ ≤ (∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F (x', r)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (C_K ^ 2) * ∫⁻ η : E,
            ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ^ 2 *
              ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        rw [hF_norm]
        gcongr

private lemma inner_slice_fourierInvHat_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {F D : E → ℂ} (hF : Integrable F volume) (hD : Integrable D (dbarMeasureE E)) :
    ∫ x' : E, F x' * starRingEnd ℂ (fourierInvHat D x') ∂volume =
      ∫ ξ : E, fourierHat F ξ * starRingEnd ℂ (D ξ) ∂(dbarMeasureE E) := by
  let μ := dbarMeasureE E
  let K : E → E → ℂ := fun x' ξ =>
    (Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * F x') * starRingEnd ℂ (D ξ)
  have hK_asm : AEStronglyMeasurable (Function.uncurry K) (volume.prod μ) := by
    have h1 : Continuous fun p : E × E => Complex.exp (-Complex.I * ↑(inner ℝ p.1 p.2)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_fst.inner continuous_snd)))
    exact (h1.aestronglyMeasurable.mul
        (hF.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)).mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        (hD.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd))
  have hK_norm : ∀ p : E × E, ‖Function.uncurry K p‖ = ‖F p.1‖ * ‖D p.2‖ := fun p => by
    dsimp only [Function.uncurry, K]
    rw [norm_mul, norm_mul, Complex.norm_conj,
      show (-Complex.I * ↑(inner ℝ p.1 p.2)) = ↑(-inner ℝ p.1 p.2) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hK_int : Integrable (Function.uncurry K) (volume.prod μ) := by
    refine Integrable.mono' (hF.norm.mul_prod hD.norm) hK_asm ?_
    filter_upwards with p; rw [hK_norm]
  have hswap := integral_integral_swap hK_int
  have hLHS : ∫ x' : E, F x' * starRingEnd ℂ (fourierInvHat D x') ∂volume =
      ∫ x' : E, (∫ ξ : E, K x' ξ ∂μ) ∂volume := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
    have hconj : starRingEnd ℂ (fourierInvHat D x') =
        ∫ ξ : E, Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * starRingEnd ℂ (D ξ) ∂μ := by
      unfold fourierInvHat
      rw [← integral_conj]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
    dsimp only
    rw [hconj, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [K]; ring
  have hRHS : ∫ ξ : E, (∫ x' : E, K x' ξ ∂volume) ∂μ =
      ∫ ξ : E, fourierHat F ξ * starRingEnd ℂ (D ξ) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp [K, fourierHat]
    rw [integral_mul_const]
  rw [hLHS, hswap, hRHS]

private lemma inner_halfSpace_ratio_comm_slice {n : ℕ} (r_prev s : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ))
    (a : C87.ChartSpace n → ℂ) (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {F G : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → SliceCCInfOnHalfSpace G → s ≤ (2 * m : ℝ) →
        ∀ {r : ℝ}, r < 0 →
          let E := C87.TangentialSpace (2 * n - 1)
          let μ := dbarMeasureE E
          ‖∫ x' : E, F (x', r) * starRingEnd ℂ (a (x', r) * TangentialBesselOp.tanBesselL2 s δ m G (x', r) -
              TangentialBesselOp.tanBesselL2 s δ m (fun z => a z * G z) (x', r)) ∂volume‖ₑ ≤
            (∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F (x', r)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
              (ENNReal.ofReal C * ∫⁻ η : E,
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
                  ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let μ := dbarMeasureE E
  let ex : ℝ := |s - 1| / 2 + (m : ℝ) + (|r_prev| / 2 + (m : ℝ))
  let c₀ : ℝ := (|s| + 2 * (m : ℝ)) * 2 ^ ex
  obtain ⟨I_a, hI_nonneg, hI_le⟩ := uniform_slice_weighted_fourierHat_L1_bound ha_cd ha_cs (2 * ex + 1)
  let C_K : ℝ := c₀ * I_a
  refine ⟨C_K ^ 2, sq_nonneg _, fun {δ} hδ {F} {G} hF hG hsm {r} hr => ?_⟩
  have haG : SliceCCInfOnHalfSpace (fun z => a z * G z) := by
    refine ⟨?_, fun t ht => ?_⟩
    · have heq : (fun w : C87.ChartSpace n => if w.2 < 0 then a w * G w else 0) =
          fun w => a w * (if w.2 < 0 then G w else 0) := by ext w; split_ifs <;> simp
      rw [heq]; exact ha_cd.continuous.aestronglyMeasurable.mul hG.1
    · obtain ⟨hcd, hcs⟩ := hG.2 t ht
      exact ⟨(ha_cd.comp (contDiff_id.prodMk contDiff_const)).mul hcd, hcs.mul_left⟩
  obtain ⟨hF_cd, hF_cs⟩ := hF.2 r hr
  obtain ⟨hG_cd, hG_cs⟩ := hG.2 r hr
  have hFr_int : Integrable (fun x' : E => F (x', r)) volume := integrable_of_contDiff_hasCompactSupport hF_cd hF_cs
  obtain ⟨hGs_int, _, heq_T1, _, _⟩ := tanBesselL2_slice_props hG hδ m hsm r hr
  obtain ⟨hg2_int, _, heq_T2, _, _⟩ := tanBesselL2_slice_props haG hδ m hsm r hr
  have hGr_int : Integrable (fun x' : E => G (x', r)) volume := integrable_of_contDiff_hasCompactSupport hG_cd hG_cs
  have hGr_hat_int : Integrable (fourierHat (fun x' : E => G (x', r))) μ := integrable_fourierHat_of_smooth_compact hG_cd hG_cs
  obtain ⟨_, _, _, _, hconv₁, hu₁_hat_int, hinv_u₁⟩ :=
    fourierHat_mul_fourierInvHat_eq_conv ha_cd ha_cs r hGs_int
  obtain ⟨_, _, _, _, hconv_aG, _, _⟩ :=
    fourierHat_mul_fourierInvHat_eq_conv ha_cd ha_cs r hGr_hat_int
  let u₁ : E → ℂ := fun x' => a (x', r) * TangentialBesselOp.tanBesselL2 s δ m G (x', r)
  let u₂ : E → ℂ := fun x' => TangentialBesselOp.tanBesselL2 s δ m (fun z => a z * G z) (x', r)
  let D : E → ℂ := fun ξ =>
    fourierHat u₁ ξ - TangentialBesselOp.tanRegSymbol s δ m ξ * fourierHat (fun z' => a (z', r) * G (z', r)) ξ
  have hu₁_eq : u₁ = fun x' => a (x', r) * fourierInvHat (fun η => TangentialBesselOp.tanRegSymbol s δ m η *
      fourierHat (fun z' => G (z', r)) η) x' := funext fun x' => by simp [u₁, heq_T1 x']
  have hu₁_hat_int' : Integrable (fourierHat u₁) μ := by rw [hu₁_eq]; exact hu₁_hat_int
  have hD_int : Integrable D μ := hu₁_hat_int'.sub hg2_int
  have hsub_inv : ∀ x' : E, u₁ x' - u₂ x' = fourierInvHat D x' := fun x' => by
    have h1 : u₁ x' = fourierInvHat (fourierHat u₁) x' := by rw [hu₁_eq]; exact (hinv_u₁ x').symm
    have h2 : u₂ x' = fourierInvHat (fun ξ => TangentialBesselOp.tanRegSymbol s δ m ξ *
        fourierHat (fun z' => a (z', r) * G (z', r)) ξ) x' := heq_T2 x'
    rw [h1, h2]
    unfold fourierInvHat
    have h1m : Integrable (fun ξ : E => Complex.exp (Complex.I * ↑(inner ℝ x' ξ)) * fourierHat u₁ ξ) μ := by
      refine Integrable.mono' hu₁_hat_int'.norm
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul
          hu₁_hat_int'.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [norm_mul, show (Complex.I * ↑(inner ℝ x' ξ)) = ↑(inner ℝ x' ξ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have h2m : Integrable (fun ξ : E => Complex.exp (Complex.I * ↑(inner ℝ x' ξ)) *
        (TangentialBesselOp.tanRegSymbol s δ m ξ * fourierHat (fun z' => a (z', r) * G (z', r)) ξ)) μ := by
      refine Integrable.mono' hg2_int.norm
        ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul hg2_int.aestronglyMeasurable) ?_
      filter_upwards with ξ
      rw [norm_mul, show (Complex.I * ↑(inner ℝ x' ξ)) = ↑(inner ℝ x' ξ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (integral_sub h1m h2m).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_))
    simp only [D, mul_sub]
  have har_cd : ContDiff ℝ ∞ (fun z' : E => a (z', r)) := ha_cd.comp (contDiff_id.prodMk contDiff_const)
  obtain ⟨Ra, hRa⟩ := (ha_cs.image continuous_fst).isBounded.subset_closedBall (0 : E)
  have har_cs : HasCompactSupport (fun z' : E => a (z', r)) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 Ra) fun x' hx' =>
      hRa ⟨(x', r), subset_tsupport a hx', rfl⟩
  have har_hat_cont : Continuous (fourierHat (fun z' : E => a (z', r))) :=
    continuous_fourierHat (integrable_of_contDiff_hasCompactSupport har_cd har_cs)
  have har_hat_int : Integrable (fourierHat (fun z' : E => a (z', r))) μ :=
    integrable_fourierHat_of_smooth_compact har_cd har_cs
  have hD_conv : ∀ ξ : E, D ξ = ∫ η : E, fourierHat (fun z' => a (z', r)) (ξ - η) *
      (TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ) *
      fourierHat (fun z' => G (z', r)) η ∂μ := by
    intro ξ
    have hu₁_hat : fourierHat u₁ ξ =
        ∫ η : E, fourierHat (fun z' => a (z', r)) (ξ - η) *
          (TangentialBesselOp.tanRegSymbol s δ m η * fourierHat (fun z' => G (z', r)) η) ∂μ := by
      rw [hu₁_eq]; exact hconv₁ ξ
    have haG_hat : fourierHat (fun z' : E => a (z', r) * G (z', r)) ξ =
        ∫ η : E, fourierHat (fun z' => a (z', r)) (ξ - η) * fourierHat (fun z' => G (z', r)) η ∂μ := by
      have heq_af : (fun z' : E => a (z', r) * G (z', r)) =
          fun z' : E => a (z', r) * fourierInvHat (fourierHat (fun w' => G (w', r))) z' :=
        funext fun z' => by rw [fourierInvHat_fourierHat_eq_of_smooth_compact hG_cd hG_cs z']
      rw [heq_af]; exact hconv_aG ξ
    have hGr_bnd : ∃ B : ℝ, 0 ≤ B ∧ ∀ η : E, ‖fourierHat (fun z' => G (z', r)) η‖ ≤ B :=
      ⟨∫ z' : E, ‖G (z', r)‖ ∂volume, integral_nonneg fun _ => norm_nonneg _, fun η => by
        unfold fourierHat
        refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
        filter_upwards with z'
        rw [norm_mul, show (-Complex.I * ↑(inner ℝ z' η)) = ↑(-inner ℝ z' η) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]⟩
    obtain ⟨BG, _, hBG_le⟩ := hGr_bnd
    have hint1 : Integrable (fun η : E => fourierHat (fun z' => a (z', r)) (ξ - η) *
        (TangentialBesselOp.tanRegSymbol s δ m η * fourierHat (fun z' => G (z', r)) η)) μ := by
      refine Integrable.mono' ((har_hat_int.norm.comp_sub_left ξ).mul_const (δ⁻¹ ^ m * BG))
        ((har_hat_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          hGs_int.aestronglyMeasurable) ?_
      filter_upwards with η
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (tanRegSymbol_norm_le_inv hsm hδ η) (hBG_le η) (norm_nonneg _) (by positivity))
        (norm_nonneg _)
    have hint2 : Integrable (fun η : E => TangentialBesselOp.tanRegSymbol s δ m ξ *
        (fourierHat (fun z' => a (z', r)) (ξ - η) * fourierHat (fun z' => G (z', r)) η)) μ := by
      refine Integrable.mono' (((har_hat_int.norm.comp_sub_left ξ).mul_const BG).const_mul
          ‖TangentialBesselOp.tanRegSymbol s δ m ξ‖)
        (aestronglyMeasurable_const.mul ((har_hat_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
          (continuous_fourierHat hGr_int).aestronglyMeasurable)) ?_
      filter_upwards with η
      rw [norm_mul, norm_mul]; gcongr; exact hBG_le η
    have hsub := integral_sub hint1 hint2
    have hD_eq : D ξ = fourierHat u₁ ξ - TangentialBesselOp.tanRegSymbol s δ m ξ *
        fourierHat (fun z' => a (z', r) * G (z', r)) ξ := rfl
    rw [hD_eq, hu₁_hat, haG_hat, ← integral_const_mul, ← hsub]
    refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_); ring
  have hinner : ∫ x' : E, F (x', r) * starRingEnd ℂ (u₁ x' - u₂ x') ∂volume =
      ∫ ξ : E, fourierHat (fun x' => F (x', r)) ξ * starRingEnd ℂ (D ξ) ∂μ := by
    simp only [hsub_inv]
    exact inner_slice_fourierInvHat_eq hFr_int hD_int
  have hsplit : ∀ ξ : E,
      fourierHat (fun x' => F (x', r)) ξ * starRingEnd ℂ (D ξ) =
        (TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ) *
          starRingEnd ℂ (D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ) := fun ξ => by
    have hpos_r : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by positivity
    have hreal : TangentialBesselOp.tanRegSymbol r_prev δ m ξ =
        (((1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
      unfold TangentialBesselOp.tanRegSymbol; norm_cast
    have hne : TangentialBesselOp.tanRegSymbol r_prev δ m ξ ≠ 0 := by rw [hreal]; exact Complex.ofReal_ne_zero.mpr hpos_r.ne'
    have hconj : starRingEnd ℂ (TangentialBesselOp.tanRegSymbol r_prev δ m ξ) =
        TangentialBesselOp.tanRegSymbol r_prev δ m ξ := by rw [hreal, Complex.conj_ofReal]
    rw [map_div₀, hconj]; field_simp [hne]
  have h_pair : ‖∫ x' : E, F (x', r) * starRingEnd ℂ (u₁ x' - u₂ x') ∂volume‖ₑ ≤
      (∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
        (∫⁻ ξ : E, ‖D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
    rw [hinner]
    simp_rw [hsplit]
    calc ‖∫ ξ : E, (TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ) *
            starRingEnd ℂ (D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ) ∂μ‖ₑ
        ≤ ∫⁻ ξ : E, ‖(TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ) *
            starRingEnd ℂ (D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ)‖ₑ ∂μ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ *
            ‖D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ∂μ := by
          refine lintegral_congr fun ξ => ?_
          rw [enorm_mul]
          congr 1
          rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
      _ ≤ (∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) *
            (∫⁻ ξ : E, ‖D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) := by
          have ha : AEStronglyMeasurable (fun ξ : E => TangentialBesselOp.tanRegSymbol r_prev δ m ξ *
              fourierHat (fun x' => F (x', r)) ξ) μ :=
            ((TangentialBesselOp.hasTemperateGrowth_tanRegSymbol r_prev hδ.le m).1.continuous.mul
              (continuous_fourierHat hFr_int)).aestronglyMeasurable
          have hT_cont : Continuous fun ξ : E => (TangentialBesselOp.tanRegSymbol r_prev δ m ξ)⁻¹ :=
            (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol r_prev hδ.le m).1.continuous.inv₀ fun ξ => by
              have hpos : (0 : ℝ) < (1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) := by positivity
              have hreal : TangentialBesselOp.tanRegSymbol r_prev δ m ξ =
                  (((1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
                unfold TangentialBesselOp.tanRegSymbol; norm_cast
              rw [hreal]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
          have hb : AEStronglyMeasurable (fun ξ : E => D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ) μ := by
            simp_rw [div_eq_mul_inv]
            exact hD_int.aestronglyMeasurable.mul hT_cont.aestronglyMeasurable
          exact ENNReal.lintegral_mul_le_Lp_mul_Lq μ ⟨by norm_num, by norm_num, by norm_num⟩ ha.enorm hb.enorm
      _ = _ := by simp only [ENNReal.rpow_two]
  have hF_norm : ∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ ^ 2 ∂μ =
      ∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F (x', r)‖ₑ ^ 2 ∂volume :=
    (tanBesselL2_slice_props hF hδ m hrp r hr).2.2.2.2.symm
  let K : E → ℝ≥0∞ := fun u =>
    ENNReal.ofReal (c₀ * (1 + ‖u‖ ^ 2) ^ ((2 * ex + 1) / 2)) * ‖fourierHat (fun z' : E => a (z', r)) u‖ₑ
  let hfn : E → ℝ≥0∞ := fun ξ => ‖D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ
  let gfn : E → ℝ≥0∞ := fun η =>
    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) * ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ
  have hKm : Measurable K :=
    (ENNReal.continuous_ofReal.comp (continuous_const.mul ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun _ => Or.inr (by positivity))))).measurable.mul har_hat_cont.enorm.measurable
  have hgm : Measurable gfn :=
    (ENNReal.continuous_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
      (fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)))))).measurable.mul
      (continuous_fourierHat hGr_int).enorm.measurable
  have hK_bnd : ∫⁻ u : E, K u ∂μ ≤ ENNReal.ofReal C_K := by
    calc ∫⁻ u : E, K u ∂μ
        = ENNReal.ofReal c₀ * ∫⁻ u : E,
            ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ ((2 * ex + 1) / 2)) * ‖fourierHat (fun z' : E => a (z', r)) u‖ₑ ∂μ := by
          have heqK : K = fun u => ENNReal.ofReal c₀ *
              (ENNReal.ofReal ((1 + ‖u‖ ^ 2) ^ ((2 * ex + 1) / 2)) * ‖fourierHat (fun z' : E => a (z', r)) u‖ₑ) := by
            ext u; dsimp [K]; rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          rw [heqK, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal c₀ * ENNReal.ofReal I_a := by gcongr; exact hI_le r
      _ = ENNReal.ofReal C_K := by rw [← ENNReal.ofReal_mul (by positivity)]
  have hh_le : ∀ ξ : E, hfn ξ ≤ ∫⁻ η : E, K (ξ - η) * gfn η ∂μ := fun ξ => by
    dsimp [hfn]
    have hpos_r : 0 < ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ := by
      have h1 : TangentialBesselOp.tanRegSymbol r_prev δ m ξ =
          (((1 + ‖ξ‖ ^ 2) ^ (r_prev / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by
        unfold TangentialBesselOp.tanRegSymbol; norm_cast
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      positivity
    rw [← ofReal_norm, norm_div, ENNReal.ofReal_div_of_pos hpos_r, ofReal_norm, ofReal_norm,
      div_eq_mul_inv, mul_comm, hD_conv ξ]
    calc (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
            ‖∫ η : E, fourierHat (fun z' => a (z', r)) (ξ - η) *
              (TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ) *
              fourierHat (fun z' => G (z', r)) η ∂μ‖ₑ
        ≤ (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
            ∫⁻ η : E, ‖fourierHat (fun z' => a (z', r)) (ξ - η) *
              (TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ) *
              fourierHat (fun z' => G (z', r)) η‖ₑ ∂μ := by
          gcongr; exact enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ η : E, (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
            (‖fourierHat (fun z' => a (z', r)) (ξ - η)‖ₑ *
              ‖TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ‖ₑ *
              ‖fourierHat (fun z' => G (z', r)) η‖ₑ) ∂μ := by
          rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (by
            rw [← ofReal_norm]; exact (ENNReal.ofReal_pos.mpr hpos_r).ne'))]
          refine lintegral_congr fun η => ?_; rw [enorm_mul, enorm_mul]
      _ ≤ ∫⁻ η : E, K (ξ - η) * gfn η ∂μ := by
          refine lintegral_mono fun η => ?_
          have hdiff := CommutatorSymbol.tanRegSymbol_diff_bound (d := 2 * n - 1) s m hδ.le ξ η
          have hrat := tanRegSymbol_ratio_peetre_le (d := 2 * n - 1) (s - 1) r_prev m hδ ξ η
          have h1 : ‖ξ - η‖ ≤ (1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) := by
            calc ‖ξ - η‖ = Real.sqrt (‖ξ - η‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (1 + ‖ξ - η‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
              _ = (1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          let ex1 : ℝ := |s - 1| / 2 + (m : ℝ)
          let ex2 : ℝ := |r_prev| / 2 + (m : ℝ)
          have hex_sum : ex1 + ex2 = ex := rfl
          have hcomb : ‖TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ‖ /
              ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ ≤
              c₀ * (1 + ‖ξ - η‖ ^ 2) ^ ((2 * ex + 1) / 2) *
                (1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2) := by
            have hdiv : ‖TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ‖ /
                ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ ≤
                (|s| + 2 * (m : ℝ)) * 2 ^ ex1 * ‖ξ - η‖ * (1 + ‖ξ - η‖ ^ 2) ^ ex1 *
                  (‖TangentialBesselOp.tanRegSymbol (s - 1) δ m η‖ / ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖) := by
              rw [norm_sub_rev, mul_div_assoc']
              exact div_le_div_of_nonneg_right (by simpa [ex1] using hdiff) hpos_r.le
            have h2pow : (2 : ℝ) ^ ex1 * 2 ^ ex2 = 2 ^ ex := by
              rw [← Real.rpow_add (by norm_num), hex_sum]
            have hnormpow : (1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ ex1 *
                (1 + ‖ξ - η‖ ^ 2) ^ ex2 = (1 + ‖ξ - η‖ ^ 2) ^ ((2 * ex + 1) / 2) := by
              rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
              congr 1; linarith [hex_sum]
            calc ‖TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ‖ /
                  ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖
                ≤ (|s| + 2 * (m : ℝ)) * 2 ^ ex1 * ‖ξ - η‖ * (1 + ‖ξ - η‖ ^ 2) ^ ex1 *
                    (2 ^ ex2 * (1 + ‖ξ - η‖ ^ 2) ^ ex2 * (1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) := by
                  refine hdiv.trans ?_
                  refine mul_le_mul_of_nonneg_left (by simpa [ex2] using hrat) (by positivity)
              _ ≤ (|s| + 2 * (m : ℝ)) * 2 ^ ex1 * (1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) *
                    (1 + ‖ξ - η‖ ^ 2) ^ ex1 * (2 ^ ex2 * (1 + ‖ξ - η‖ ^ 2) ^ ex2 *
                      (1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) := by
                  gcongr
              _ = (|s| + 2 * (m : ℝ)) * (2 ^ ex1 * 2 ^ ex2) *
                    ((1 + ‖ξ - η‖ ^ 2) ^ (1 / 2 : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ ex1 * (1 + ‖ξ - η‖ ^ 2) ^ ex2) *
                    (1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2) := by ring
              _ = c₀ * (1 + ‖ξ - η‖ ^ 2) ^ ((2 * ex + 1) / 2) * (1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2) := by
                  rw [h2pow, hnormpow]
          have hcomb_en : (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
                ‖TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ‖ₑ ≤
              ENNReal.ofReal (c₀ * (1 + ‖ξ - η‖ ^ 2) ^ ((2 * ex + 1) / 2)) *
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) := by
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_inv_of_pos hpos_r,
              ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos_r.le),
              ← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [inv_mul_eq_div]
            exact hcomb
          calc (‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
                  (‖fourierHat (fun z' => a (z', r)) (ξ - η)‖ₑ *
                    ‖TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ‖ₑ *
                    ‖fourierHat (fun z' => G (z', r)) η‖ₑ)
              = ((‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ)⁻¹ *
                    ‖TangentialBesselOp.tanRegSymbol s δ m η - TangentialBesselOp.tanRegSymbol s δ m ξ‖ₑ) *
                  ‖fourierHat (fun z' => a (z', r)) (ξ - η)‖ₑ * ‖fourierHat (fun z' => G (z', r)) η‖ₑ := by ring
            _ ≤ (ENNReal.ofReal (c₀ * (1 + ‖ξ - η‖ ^ 2) ^ ((2 * ex + 1) / 2)) *
                    ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2))) *
                  ‖fourierHat (fun z' => a (z', r)) (ξ - η)‖ₑ * ‖fourierHat (fun z' => G (z', r)) η‖ₑ := by gcongr
            _ = K (ξ - η) * gfn η := by dsimp [K, gfn]; ring
  have hsch := schur_lintegral_sq_le hKm hgm (mul_nonneg (by positivity) hI_nonneg) hK_bnd hh_le
  have hG_bnd : ∫⁻ ξ : E, ‖D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (C_K ^ 2) * ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
        ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ := by
    refine hsch.trans_eq ?_
    congr 1
    refine lintegral_congr fun η => ?_
    dsimp [gfn]; rw [mul_pow]
  calc ‖∫ x' : E, F (x', r) * starRingEnd ℂ (u₁ x' - u₂ x') ∂volume‖ₑ
      ≤ (∫⁻ ξ : E, ‖TangentialBesselOp.tanRegSymbol r_prev δ m ξ * fourierHat (fun x' => F (x', r)) ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) *
          (∫⁻ ξ : E, ‖D ξ / TangentialBesselOp.tanRegSymbol r_prev δ m ξ‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := h_pair
    _ ≤ (∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F (x', r)‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal (C_K ^ 2) * ∫⁻ η : E,
            ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
              ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
        rw [hF_norm]
        gcongr

end Step3SliceBounds

section Step4Helpers

private lemma ckInterClosureW9_comp_clm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) (k : ℕ)
    {G₁ G₂ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (Φ : G₁ →L[ℝ] G₂) {g : E → G₁} (hg : C83.W9.CkInterClosureW9 k I O g) :
    C83.W9.CkInterClosureW9 k I O (fun y => Φ (g y)) := by
  have hcd : ContDiffOn ℝ k (fun y => Φ (g y)) (O ∩ I) :=
    (Φ.contDiff.contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).comp hg.1
      (fun _ _ => Set.mem_univ _)
  have hcont : ContinuousOn (fun y => Φ (g y)) (O ∩ closure I) :=
    Φ.continuous.comp_continuousOn hg.2.1
  refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hg.2.2 m hm1 hmk
  let compL : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G₁ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin m => E) G₂ :=
    LinearMap.mkContinuous
      { toFun := Φ.compContinuousMultilinearMap
        map_add' := fun M₁ M₂ => by ext v; simp
        map_smul' := fun c M => by ext v; simp }
      ‖Φ‖ (fun M => Φ.norm_compContinuousMultilinearMap_le M)
  refine ⟨fun y => Φ.compContinuousMultilinearMap (Dm y),
    compL.continuous.comp_continuousOn hDm_cont, fun x hx => ?_⟩
  dsimp only
  rw [hDm_eq x hx]
  have hca : ContDiffAt ℝ k g x := hg.1.contDiffAt ((hO.inter hI).mem_nhds hx)
  exact (Φ.iteratedFDeriv_comp_left hca (by exact_mod_cast hmk)).symm

private lemma isOpen_image_subset_Uc {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) :
    IsOpen (sys.Ψ '' O) := by
  rw [Metric.isOpen_iff]
  rintro _ ⟨z, hzO, rfl⟩
  have hyUc : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hO_sub hzO, rfl⟩
  have hnhds : sys.Ψinv ⁻¹' O ∈ 𝓝 (sys.Ψ z) :=
    (sys.smooth_Ψinv.continuousOn.continuousAt (sys.isOpen_image.mem_nhds hyUc)).preimage_mem_nhds
      (hO.mem_nhds (by rwa [sys.left_inv z (hO_sub hzO)]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem (sys.isOpen_image.mem_nhds hyUc) hnhds)
  refine ⟨r, hr, fun w hw => ?_⟩
  obtain ⟨⟨z', hz', hw_eq⟩, hwO⟩ := hball hw
  exact ⟨sys.Ψinv w, hwO, sys.right_inv ⟨z', hz', hw_eq⟩⟩

private lemma ckInterClosureW9_comp_diffeo {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) :
    ∀ (k : ℕ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Cn n → F},
      C83.W9.CkInterClosureW9 k S.Ω O g →
      C83.W9.CkInterClosureW9 k (C87.halfSpaceOpen (2 * n - 1)) (sys.Ψ '' O)
        (fun y => g (sys.Ψinv y)) := by
  intro k
  have hU_open : IsOpen (sys.Ψ '' O) := isOpen_image_subset_Uc sys hO hO_sub
  have hU_sub : sys.Ψ '' O ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hH_eq : C87.halfSpaceOpen (2 * n - 1) =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ) :=
    Set.ext fun y => by simp [C87.halfSpaceOpen]
  have hH_open : IsOpen (C87.halfSpaceOpen (2 * n - 1)) := by
    rw [hH_eq]; exact isOpen_univ.prod isOpen_Iio
  have hclosure : closure (C87.halfSpaceOpen (2 * n - 1)) = C87.halfSpaceClosed (2 * n - 1) := by
    rw [hH_eq, closure_prod_eq, closure_univ, closure_Iio]
    exact Set.ext fun y => by simp [C87.halfSpaceClosed]
  have hmap_open : Set.MapsTo sys.Ψinv (sys.Ψ '' O ∩ C87.halfSpaceOpen (2 * n - 1)) (O ∩ S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hyH⟩
    have hzUc : z ∈ sys.Uc := hO_sub hzO
    have hr : S.r z < 0 := by
      change (sys.Ψ z).2 < 0 at hyH
      rwa [sys.last_eq_r z hzUc] at hyH
    rw [sys.left_inv z hzUc]
    exact ⟨hzO, (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)).mpr hr⟩
  have hmap_cl : Set.MapsTo sys.Ψinv (sys.Ψ '' O ∩ C87.halfSpaceClosed (2 * n - 1)) (O ∩ closure S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hycl⟩
    have hzUc : z ∈ sys.Uc := hO_sub hzO
    have hr : S.r z ≤ 0 := by
      change (sys.Ψ z).2 ≤ 0 at hycl
      rwa [sys.last_eq_r z hzUc] at hycl
    rw [sys.left_inv z hzUc]
    exact ⟨hzO, (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr hr⟩
  induction k with
  | zero =>
    intro F _ _ g hg
    have hΨinv_cont : ContinuousOn sys.Ψinv (sys.Ψ '' O ∩ closure (C87.halfSpaceOpen (2 * n - 1))) :=
      (sys.smooth_Ψinv.continuousOn.mono hU_sub).mono Set.inter_subset_left
    have hcont : ContinuousOn (fun y => g (sys.Ψinv y)) (sys.Ψ '' O ∩ closure (C87.halfSpaceOpen (2 * n - 1))) := by
      rw [hclosure]
      exact hg.2.1.comp ((sys.smooth_Ψinv.continuousOn.mono hU_sub).mono Set.inter_subset_left) hmap_cl
    have hcd0 : ContDiffOn ℝ (0 : ℕ) (fun y => g (sys.Ψinv y)) (sys.Ψ '' O ∩ C87.halfSpaceOpen (2 * n - 1)) := by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (contDiffOn_zero.mp hg.1).comp ((sys.smooth_Ψinv.continuousOn.mono hU_sub).mono Set.inter_subset_left) hmap_open
    exact ⟨hcd0, hcont, fun m hm1 hm0 => absurd (hm1.trans hm0) (by decide)⟩
  | succ k ih =>
    intro F _ _ g hg
    have hΨinv_cd : ContDiffOn ℝ (k + 1 : ℕ) sys.Ψinv (sys.Ψ '' O ∩ C87.halfSpaceOpen (2 * n - 1)) :=
      ((sys.smooth_Ψinv.mono hU_sub).mono Set.inter_subset_left).of_le (by simp)
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun y => g (sys.Ψinv y)) (sys.Ψ '' O ∩ C87.halfSpaceOpen (2 * n - 1)) :=
      hg.1.comp hΨinv_cd hmap_open
    have hcont : ContinuousOn (fun y => g (sys.Ψinv y)) (sys.Ψ '' O ∩ closure (C87.halfSpaceOpen (2 * n - 1))) := by
      rw [hclosure]
      exact hg.2.1.comp ((sys.smooth_Ψinv.continuousOn.mono hU_sub).mono Set.inter_subset_left) hmap_cl
    obtain ⟨u₁, hu₁_ck, hu₁_eq⟩ := ckInterClosureW9_fderiv S.isOpen_Ω hO hg
    let B : (C87.ChartSpace n →L[ℝ] Cn n) →L[ℝ] (Cn n →L[ℝ] F) →L[ℝ] (C87.ChartSpace n →L[ℝ] F) :=
      (ContinuousLinearMap.compL ℝ (C87.ChartSpace n) (Cn n) F).flip
    have hDΨ_cd : ContDiffOn ℝ ∞ (fderiv ℝ sys.Ψinv) (sys.Ψ '' O) :=
      (sys.smooth_Ψinv.fderiv_of_isOpen sys.isOpen_image le_rfl).mono hU_sub
    have hu₁_comp := ih hu₁_ck
    have hD_comp := ckInterClosureW9_bilinear hH_open hU_open k B hDΨ_cd hu₁_comp
    let D_sum : C87.ChartSpace n → (C87.ChartSpace n →L[ℝ] F) :=
      fun y => B (fderiv ℝ sys.Ψinv y) (u₁ (sys.Ψinv y))
    have hD_sum_eq : ∀ y ∈ sys.Ψ '' O ∩ C87.halfSpaceOpen (2 * n - 1),
        D_sum y = fderiv ℝ (fun w => g (sys.Ψinv w)) y := by
      intro y hy
      have hz := hmap_open hy
      have hdg : DifferentiableAt ℝ g (sys.Ψinv y) :=
        (hg.1.differentiableOn (by simp)).differentiableAt ((hO.inter S.isOpen_Ω).mem_nhds hz)
      have hdψ : DifferentiableAt ℝ sys.Ψinv y :=
        ((sys.smooth_Ψinv.mono hU_sub).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hy.1)
      have hcomp := fderiv_comp y hdg hdψ
      change D_sum y = fderiv ℝ (g ∘ sys.Ψinv) y
      rw [hcomp]
      dsimp [D_sum, B]
      rw [hu₁_eq (sys.Ψinv y) hz]
    refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
    rcases m with _ | m'
    · exact absurd hm1 (by omega)
    · by_cases hm0 : m' = 0
      · subst hm0
        refine ⟨fun y => (continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) F).symm (D_sum y),
          (continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) F).symm.continuous.comp_continuousOn hD_comp.2.1,
          fun y hy => ?_⟩
        dsimp only
        rw [hD_sum_eq y hy]
        symm
        rw [← (continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) F).symm_apply_apply (iteratedFDeriv ℝ 1 _ y)]
        congr 1
        refine ContinuousLinearMap.ext fun v => ?_
        rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        rfl
      · have hm'_ge1 : 1 ≤ m' := Nat.pos_of_ne_zero hm0
        obtain ⟨Dm', hDm'_cont, hDm'_eq⟩ := hD_comp.2.2 m' hm'_ge1 (by omega)
        refine ⟨fun y => (continuousMultilinearCurryRightEquiv' ℝ m' (C87.ChartSpace n) F).symm (Dm' y),
          (continuousMultilinearCurryRightEquiv' ℝ m' (C87.ChartSpace n) F).symm.continuous.comp_continuousOn hDm'_cont,
          fun y hy => ?_⟩
        dsimp only
        rw [hDm'_eq y hy, iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply]
        congr 1
        have hev : fderiv ℝ (fun w => g (sys.Ψinv w)) =ᶠ[𝓝 y] D_sum :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨sys.Ψ '' O ∩ C87.halfSpaceOpen (2 * n - 1), (hU_open.inter hH_open).mem_nhds hy,
              fun z hz => (hD_sum_eq z hz).symm⟩
        exact eventuallyEq_iteratedFDeriv_eq m' hev.symm

private lemma ckInterClosureW9_coeffIJ {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {u : PQForm n p q}
    (hu : C83.W9.SmoothOnClosureW9 S.Ω u) (I : MultiIdx n p) (J : MultiIdx n q) (k : ℕ) :
    C83.W9.CkInterClosureW9 k S.Ω sys.Uc (sys.coeffIJ u I J) := by
  let coordCn (j : Fin n) : Cn n →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun v => v.ofLp j
        map_add' := fun x y => by simp
        map_smul' := fun r x => by simp }
      1 (fun v => by change ‖v.ofLp j‖ ≤ 1 * ‖v‖; rw [one_mul]; exact PiLp.norm_apply_le v j)
  let coordFiber (I' : MultiIdx n p) (J' : MultiIdx n q) : FormFiber n p q →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f.coeff I' J'
        map_add' := fun f g => by simp
        map_smul' := fun r f => by simp }
      1 (fun f => by change ‖f.coeff I' J'‖ ≤ 1 * ‖f‖; rw [one_mul]; exact PiLp.norm_apply_le f (I', J'))
  let detFn1 (I' : MultiIdx n p) : Cn n → ℂ := fun z =>
    ((C87.frameMatrix (fun a => sys.L a z)).submatrix I'.toTuple I.toTuple).det
  let detFn2 (J' : MultiIdx n q) : Cn n → ℂ := fun z =>
    (((C87.frameMatrix (fun a => sys.L a z)).map (starRingEnd ℂ)).submatrix J'.toTuple J.toTuple).det
  have hcoord : ∀ j v, coordCn j v = v.ofLp j := fun _ _ => rfl
  have hprod_cd : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Cn n → ℂ),
      (∀ a ∈ s, ContDiffOn ℝ ∞ (f a) sys.Uc) →
      ContDiffOn ℝ ∞ (fun z => ∏ a ∈ s, f a z) sys.Uc := by
    intro ι _ s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Cn n => (1 : ℂ)) sys.Uc)
    | insert a s ha ih =>
      intro f hf
      have heq : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z :=
        funext fun z => Finset.prod_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih f fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hdet1_cd : ∀ I', ContDiffOn ℝ ∞ (detFn1 I') sys.Uc := fun I' => by
    have hdet_eq : detFn1 I' = fun z => ∑ σ : Equiv.Perm (Fin p),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin p,
          coordCn (I'.toTuple (σ a)) (sys.L (I.toTuple a) z) := by
      ext z
      dsimp [detFn1]
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, C87.frameMatrix, hcoord]
    rw [hdet_eq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (hprod_cd Finset.univ _ fun a _ => ?_)
    exact (coordCn (I'.toTuple (σ a))).contDiff.comp_contDiffOn (sys.smooth_L (I.toTuple a))
  have hdet2_cd : ∀ J', ContDiffOn ℝ ∞ (detFn2 J') sys.Uc := fun J' => by
    have hdet_eq : detFn2 J' = fun z => ∑ σ : Equiv.Perm (Fin q),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin q,
          Complex.conjCLE (coordCn (J'.toTuple (σ a)) (sys.L (J.toTuple a) z)) := by
      ext z
      dsimp [detFn2]
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, C87.frameMatrix, hcoord]
    rw [hdet_eq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (hprod_cd Finset.univ _ fun a _ => ?_)
    exact Complex.conjCLE.contDiff.comp_contDiffOn
      ((coordCn (J'.toTuple (σ a))).contDiff.comp_contDiffOn (sys.smooth_L (J.toTuple a)))
  have hsum_eq : sys.coeffIJ u I J = fun z =>
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        (detFn1 I' z * detFn2 J' z) * (coordFiber I' J' (u z)) := by
    ext z
    change (C87.frameCoeff (fun a => sys.L a z) (u z)).coeff I J = _
    change ∑ I', ∑ J', (u z).coeff I' J' * detFn1 I' z * detFn2 J' z = _
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    have hcf : coordFiber I' J' (u z) = (u z).coeff I' J' := rfl
    rw [hcf]; ring
  rw [hsum_eq]
  have hadd_sum : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
      (f : ι → Cn n → ℂ),
      (∀ i ∈ s, C83.W9.CkInterClosureW9 k S.Ω sys.Uc (f i)) →
      C83.W9.CkInterClosureW9 k S.Ω sys.Uc (fun z => ∑ i ∈ s, f i z) := by
    intro ι _ s
    induction s using Finset.induction_on with
    | empty =>
      intro f _
      simp only [Finset.sum_empty]
      exact ⟨contDiffOn_const, continuousOn_const, fun m hm1 _ =>
        ⟨0, continuousOn_const, fun x _ => by rw [show (fun _ : Cn n => (0 : ℂ)) = fun _ => 0 from rfl,
          iteratedFDeriv_const_of_ne (by omega)]⟩⟩
    | insert a s ha ih =>
      intro f hf
      have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
        funext fun z => Finset.sum_insert ha
      rw [heq]
      exact ckInterClosureW9_add S.isOpen_Ω sys.isOpen_Uc (hf a (Finset.mem_insert_self a s))
        (ih f fun i hi => hf i (Finset.mem_insert_of_mem hi))
  refine hadd_sum Finset.univ (fun I' z => ∑ J' : MultiIdx n q,
    (detFn1 I' z * detFn2 J' z) * coordFiber I' J' (u z)) fun I' _ => ?_
  refine hadd_sum Finset.univ (fun J' z =>
    (detFn1 I' z * detFn2 J' z) * coordFiber I' J' (u z)) fun J' _ => ?_
  have hu_ck : C83.W9.CkInterClosureW9 k S.Ω sys.Uc (fun z => coordFiber I' J' (u z)) :=
    ckInterClosureW9_comp_clm S.isOpen_Ω sys.isOpen_Uc k (coordFiber I' J')
      ((hu k).mono_open (Set.subset_univ _))
  exact ckInterClosureW9_bilinear S.isOpen_Ω sys.isOpen_Uc k
    (ContinuousLinearMap.mul ℝ ℂ) ((hdet1_cd I').mul (hdet2_cd J')) hu_ck

private lemma contDiff_cutoff_chart_mul {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {η : C87.ChartSpace n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ sys.Ψ '' U)
    {g : C87.ChartSpace n → ℂ} (hg_cd : ContDiffOn ℝ ∞ g (sys.Ψ '' sys.Uc)) :
    open Classical in
    let F : C87.ChartSpace n → ℂ := fun y => if y ∈ sys.Ψ '' sys.Uc then (η y : ℂ) * g y else 0
    ContDiff ℝ ∞ F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport η := by
  classical
  intro F
  have _ := hU
  let W : Set (C87.ChartSpace n) := (tsupport η)ᶜ
  have hW : IsOpen W := (isClosed_tsupport η).isOpen_compl
  have hcover : sys.Ψ '' sys.Uc ∪ W = Set.univ := by
    ext y
    by_cases hy : y ∈ tsupport η
    · simp [Set.image_mono hU_sub (hη_sub hy)]
    · simp [W, hy]
  have hF_cd : ContDiff ℝ ∞ F := by
    rw [← contDiffOn_univ, ← hcover]
    refine ((sys.isOpen_image.union hW).contDiffOn_iff).mpr fun y hy => ?_
    rcases hy with hyUc | hyW
    · have h1 : ContDiffOn ℝ ∞ (fun w => (η w : ℂ) * g w) (sys.Ψ '' sys.Uc) :=
        ((Complex.ofRealCLM.contDiff.comp hη_cd).contDiffOn).mul hg_cd
      exact ((h1.congr fun w hw => by dsimp only [F]; split_ifs; simp_all).contDiffAt
        (sys.isOpen_image.mem_nhds hyUc)).contDiffWithinAt
    · have h1 : ContDiffOn ℝ ∞ (fun _ : C87.ChartSpace n => (0 : ℂ)) W := contDiffOn_const
      refine ((h1.congr fun w hw => ?_).contDiffAt (hW.mem_nhds hyW)).contDiffWithinAt
      have hη0 : η w = 0 := image_eq_zero_of_notMem_tsupport hw
      dsimp only [F]; split_ifs <;> simp [hη0]
  have hF_ts : tsupport F ⊆ tsupport η :=
    closure_minimal (fun y hy => by
      by_contra hnot
      have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hnot
      exact hy (by dsimp only [F]; split_ifs <;> simp [hη0])) (isClosed_tsupport η)
  exact ⟨hF_cd, hη_cs.of_isClosed_subset (isClosed_tsupport F) hF_ts, hF_ts⟩

open Classical in
private noncomputable def zeroExtMul {n : ℕ} (O : Set (C87.ChartSpace n))
    (η : C87.ChartSpace n → ℝ) (g : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  fun y => if y ∈ O then (η y : ℂ) * g y else 0

private lemma ckHalfSpace_zeroExtMul {n : ℕ} {O : Set (C87.ChartSpace n)} (hO : IsOpen O)
    {η : C87.ChartSpace n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_sub : tsupport η ⊆ O)
    {g : C87.ChartSpace n → ℂ}
    (hg : ∀ k : ℕ, C83.W9.CkInterClosureW9 k (C87.halfSpaceOpen (2 * n - 1)) O g)
    (k : ℕ) :
    CkHalfSpace k (zeroExtMul O η g) := by
  classical
  have hH_eq : C87.halfSpaceOpen (2 * n - 1) =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ) :=
    Set.ext fun y => by simp [C87.halfSpaceOpen]
  have hHcl_eq : C87.halfSpaceClosed (2 * n - 1) =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic (0 : ℝ) :=
    Set.ext fun y => by simp [C87.halfSpaceClosed]
  have hH_open : IsOpen (C87.halfSpaceOpen (2 * n - 1)) := by
    rw [hH_eq]; exact isOpen_univ.prod isOpen_Iio
  have hclosure : closure (C87.halfSpaceOpen (2 * n - 1)) = C87.halfSpaceClosed (2 * n - 1) := by
    rw [hH_eq, closure_prod_eq, closure_univ, closure_Iio, ← hHcl_eq]
  have hW : IsOpen (tsupport η)ᶜ := (isClosed_tsupport η).isOpen_compl
  have hcover : O ∪ (tsupport η)ᶜ = Set.univ := by
    ext y
    by_cases hy : y ∈ tsupport η
    · simp [hη_sub hy]
    · simp [hy]
  have hck_mul₀ := ckInterClosureW9_bilinear hH_open hO k
    (ContinuousLinearMap.mul ℝ ℂ) (Complex.ofRealCLM.contDiff.comp hη_cd).contDiffOn (hg k)
  have heq_mul : (fun y => ((ContinuousLinearMap.mul ℝ ℂ) ((Complex.ofRealCLM ∘ η) y)) (g y)) =
      fun y => (η y : ℂ) * g y := rfl
  have hck_mul : C83.W9.CkInterClosureW9 k (C87.halfSpaceOpen (2 * n - 1)) O
      (fun y => (η y : ℂ) * g y) := by
    rwa [← heq_mul]
  have hcd : ContDiffOn ℝ k (zeroExtMul O η g) (Set.univ ×ˢ Set.Iio (0 : ℝ)) := by
    rw [← hH_eq, show C87.halfSpaceOpen (2 * n - 1) = Set.univ ∩ C87.halfSpaceOpen (2 * n - 1) from
        (Set.univ_inter _).symm, ← hcover, Set.union_inter_distrib_right]
    exact ContDiffOn.union_of_isOpen
      (hck_mul.1.congr fun y hy => by dsimp only [zeroExtMul]; split_ifs <;> simp_all)
      ((contDiffOn_const (c := (0 : ℂ))).congr fun y hy => by
        have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy.1
        dsimp only [zeroExtMul]; split_ifs <;> simp [hη0])
      (hO.inter hH_open) (hW.inter hH_open)
  have hcont : ContinuousOn (zeroExtMul O η g) (Set.univ ×ˢ Set.Iic (0 : ℝ)) := by
    rw [← hHcl_eq]
    intro y hy
    by_cases hyO : y ∈ O
    · have hev : zeroExtMul O η g =ᶠ[𝓝 y] fun w => (η w : ℂ) * g w :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨O, hO.mem_nhds hyO, fun w hw => by dsimp only [zeroExtMul]; split_ifs; simp_all⟩
      have hcw := hck_mul.2.1 y ⟨hyO, by rwa [hclosure]⟩
      have hnh : 𝓝[O ∩ closure (C87.halfSpaceOpen (2 * n - 1))] y =
          𝓝[C87.halfSpaceClosed (2 * n - 1)] y := by
        rw [hclosure, Set.inter_comm]
        exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO))
      exact ContinuousWithinAt.congr_of_eventuallyEq (hcw.mono_left hnh.ge)
        (eventually_nhdsWithin_of_eventually_nhds hev)
        (by dsimp only [zeroExtMul]; split_ifs; simp_all)
    · have hyW : y ∈ (tsupport η)ᶜ := by
        have := Set.mem_univ y; rw [← hcover] at this
        rcases this with h | h <;> [exact absurd h hyO; exact h]
      have hev : zeroExtMul O η g =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport η)ᶜ, hW.mem_nhds hyW, fun w hw => by
            have hη0 : η w = 0 := image_eq_zero_of_notMem_tsupport hw
            dsimp only [zeroExtMul]; split_ifs <;> simp [hη0]⟩
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm₀, hDm₀_cont, hDm₀_eq⟩ := hck_mul.2.2 m hm1 hmk
  let Dm : C87.ChartSpace n → ContinuousMultilinearMap ℝ (fun _ : Fin m => C87.ChartSpace n) ℂ :=
    fun y => if y ∈ O then Dm₀ y else 0
  have hDm_zero_on_WHcl : ∀ w ∈ (tsupport η)ᶜ ∩ C87.halfSpaceClosed (2 * n - 1), Dm w = 0 :=
    fun w ⟨hw, hwH⟩ => by
      by_cases hwO : w ∈ O
      · have hw_cl : w ∈ closure (O ∩ (tsupport η)ᶜ ∩ C87.halfSpaceOpen (2 * n - 1)) := by
          rw [Metric.mem_closure_iff]
          intro ε hε
          obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhds_iff.mp ((hO.inter hW).mem_nhds ⟨hwO, hw⟩)
          have hw_clH : w ∈ closure (C87.halfSpaceOpen (2 * n - 1)) := by rwa [hclosure]
          obtain ⟨z, hzH, hzd⟩ := Metric.mem_closure_iff.mp hw_clH (min ε δ) (lt_min hε hδ)
          refine ⟨z, ⟨hδ_sub (Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_lt_of_le hzd (min_le_right _ _))), hzH⟩,
            lt_of_lt_of_le hzd (min_le_left _ _)⟩
        have hvan : ∀ z ∈ O ∩ (tsupport η)ᶜ ∩ C87.halfSpaceOpen (2 * n - 1), Dm₀ z = 0 :=
          fun z ⟨⟨hzO, hzW⟩, hzH⟩ => by
            rw [hDm₀_eq z ⟨hzO, hzH⟩]
            have hev0 : (fun x => (η x : ℂ) * g x) =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport η)ᶜ, hW.mem_nhds hzW, fun x hx => by
                have hη0 : η x = 0 := image_eq_zero_of_notMem_tsupport hx
                simp [hη0]⟩
            rw [(hev0.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
            rfl
        have htend : Filter.Tendsto Dm₀ (𝓝[O ∩ (tsupport η)ᶜ ∩ C87.halfSpaceOpen (2 * n - 1)] w) (𝓝 (Dm₀ w)) :=
          (hDm₀_cont w ⟨hwO, by rwa [hclosure]⟩).mono_left
            (nhdsWithin_mono _ fun z ⟨⟨hzO, _⟩, hzH⟩ => ⟨hzO, subset_closure hzH⟩)
        have htend0 : Filter.Tendsto Dm₀ (𝓝[O ∩ (tsupport η)ᶜ ∩ C87.halfSpaceOpen (2 * n - 1)] w) (𝓝 0) :=
          tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun z hz => (hvan z hz).symm)
        have : (𝓝[O ∩ (tsupport η)ᶜ ∩ C87.halfSpaceOpen (2 * n - 1)] w).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp hw_cl
        dsimp only [Dm]; split_ifs; exact tendsto_nhds_unique htend htend0
      · dsimp only [Dm]; split_ifs; simp_all
  refine ⟨Dm, ?_, fun y hy => ?_⟩
  · rw [← hHcl_eq]
    intro y hy
    by_cases hyO : y ∈ O
    · have hev : Dm =ᶠ[𝓝 y] Dm₀ :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨O, hO.mem_nhds hyO, fun w hw => by dsimp only [Dm]; split_ifs <;> simp_all⟩
      have hcw := hDm₀_cont y ⟨hyO, by rwa [hclosure]⟩
      have hnh : 𝓝[O ∩ closure (C87.halfSpaceOpen (2 * n - 1))] y =
          𝓝[C87.halfSpaceClosed (2 * n - 1)] y := by
        rw [hclosure, Set.inter_comm]
        exact nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hyO))
      exact ContinuousWithinAt.congr_of_eventuallyEq (hcw.mono_left hnh.ge)
        (eventually_nhdsWithin_of_eventually_nhds hev)
        (by dsimp only [Dm]; split_ifs <;> simp_all)
    · have hyW : y ∈ (tsupport η)ᶜ := by
        have := Set.mem_univ y; rw [← hcover] at this
        rcases this with h | h <;> [exact absurd h hyO; exact h]
      have hev : Filter.EventuallyEq (𝓝[C87.halfSpaceClosed (2 * n - 1)] y) Dm (fun _ => 0) :=
        eventually_nhdsWithin_iff.mpr
          (Filter.eventually_of_mem (hW.mem_nhds hyW) fun w hw hwH => hDm_zero_on_WHcl w ⟨hw, hwH⟩)
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (hDm_zero_on_WHcl y ⟨hyW, hy⟩)
  · rw [← hH_eq] at hy
    by_cases hyO : y ∈ O
    · have hev : zeroExtMul O η g =ᶠ[𝓝 y] fun w => (η w : ℂ) * g w :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨O, hO.mem_nhds hyO, fun w hw => by dsimp only [zeroExtMul]; split_ifs <;> simp_all⟩
      dsimp only [Dm]; split_ifs
      · rw [hDm₀_eq y ⟨hyO, hy⟩, (hev.iteratedFDeriv ℝ m).eq_of_nhds]
      · simp_all
    · have hyW : y ∈ (tsupport η)ᶜ := by
        have := Set.mem_univ y; rw [← hcover] at this
        rcases this with h | h <;> [exact absurd h hyO; exact h]
      have hev : zeroExtMul O η g =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨(tsupport η)ᶜ, hW.mem_nhds hyW, fun w hw => by
          have hη0 : η w = 0 := image_eq_zero_of_notMem_tsupport hw
          dsimp only [zeroExtMul]; split_ifs <;> simp [hη0]⟩
      dsimp only [Dm]; split_ifs
      · simp_all
      · rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]; rfl

private lemma tildeCoeff_mul_cutoff_schwartz {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u)
    {η : C87.ChartSpace n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ sys.Ψ '' U)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    ∃ G : C87.ChartSpace n → ℂ,
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
        Set.EqOn (fun y => (η y : ℂ) * C83.W9.tildeCoeff sys u I J y) G
          ((Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic (0 : ℝ)) := by
  let _ := hU
  have hf_ck : ∀ k : ℕ, CkHalfSpace k
      (zeroExtMul (sys.Ψ '' sys.Uc) η (fun y => sys.coeffIJ u I J (sys.Ψinv y))) := fun k =>
    ckHalfSpace_zeroExtMul sys.isOpen_image hη_cd (hη_sub.trans (Set.image_mono hU_sub))
      (fun m => ckInterClosureW9_comp_diffeo sys sys.isOpen_Uc Set.Subset.rfl m
        (ckInterClosureW9_coeffIJ sys hu I J m)) k
  obtain ⟨G₀, hG₀_cd, hG₀_eq⟩ := seeley_prod hf_ck
  obtain ⟨η₂, hη₂_cd, hη₂_cs, _, _, hη₂_eq⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hη_cs.isCompact isOpen_univ
      (Set.subset_univ _)
  refine ⟨fun y => (η₂ y : ℂ) * G₀ y,
    (Complex.ofRealCLM.contDiff.comp hη₂_cd).mul hG₀_cd,
    (hη₂_cs.comp_left Complex.ofReal_zero).mul_right, fun y hy => ?_⟩
  have hf_eq : zeroExtMul (sys.Ψ '' sys.Uc) η (fun y => sys.coeffIJ u I J (sys.Ψinv y)) y =
      (η y : ℂ) * C83.W9.tildeCoeff sys u I J y := by
    have hy_le : y.2 ≤ 0 := hy.2
    unfold zeroExtMul
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc <;> simp [C83.W9.tildeCoeff, hyUc, hy_le]
  have hG₀y : G₀ y = zeroExtMul (sys.Ψ '' sys.Uc) η (fun y => sys.coeffIJ u I J (sys.Ψinv y)) y :=
    hG₀_eq hy
  dsimp only
  rw [← hf_eq, ← hG₀y]
  by_cases hy_ts : y ∈ tsupport η
  · rw [hη₂_eq y hy_ts, Complex.ofReal_one, one_mul]
  · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy_ts
    have hf0 : zeroExtMul (sys.Ψ '' sys.Uc) η (fun y => sys.coeffIJ u I J (sys.Ψinv y)) y = 0 := by
      unfold zeroExtMul; split_ifs <;> simp [hη0]
    rw [hG₀y, hf0, mul_zero]

private lemma tangentialMultFn_eq_fourierInvHat {n : ℕ} (sym : C87.TangentialSpace (2 * n - 1) → ℂ)
    (g : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) :
    TangentialMultiplier.tangentialMultFn sym g y =
      fourierInvHat (fun ξ => sym ξ * fourierHat (fun z' => g (z', y.2)) ξ) y.1 := by
  let E := C87.TangentialSpace (2 * n - 1)
  let c : ℝ := FourierSobolev.unitaryScale (Module.finrank ℝ E)
  have hsq : (c : ℂ) * (c : ℂ) = (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) := by
    dsimp [c]; norm_cast; rw [← sq, FourierSobolev.unitaryScale_sq]
  unfold TangentialMultiplier.tangentialMultFn FourierSobolev.unitaryFourierInvIntegral
    FourierSobolev.unitaryFourierIntegral fourierInvHat fourierHat
  rw [dbarMeasureE_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul, ← hsq, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp [c]; ring

private lemma sliceCCInf_of_contDiff_hasCompactSupport {n : ℕ} {G : C87.ChartSpace n → ℂ}
    (hG_cd : ContDiff ℝ ∞ G) (hG_cs : HasCompactSupport G) :
    SliceCCInfOnHalfSpace G := by
  refine ⟨?_, fun r _ => ?_⟩
  · have hms : MeasurableSet ((Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ)) :=
      MeasurableSet.univ.prod measurableSet_Iio
    have heq : (fun w : C87.ChartSpace n => if w.2 < 0 then G w else 0) =
        Set.indicator ((Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ)) G := by
      ext w; by_cases hw : w.2 < 0 <;> simp [hw]
    rw [heq]
    exact hG_cd.continuous.aestronglyMeasurable.indicator hms
  · refine ⟨hG_cd.comp (contDiff_id.prodMk contDiff_const), ?_⟩
    obtain ⟨R, hR⟩ := (hG_cs.image continuous_fst).isBounded.subset_closedBall (0 : C87.TangentialSpace (2 * n - 1))
    exact HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' =>
      hR ⟨(x', r), subset_tsupport G hx', rfl⟩

private lemma sliceCCInf_congr_halfSpace {n : ℕ} {f G : C87.ChartSpace n → ℂ}
    (hG : SliceCCInfOnHalfSpace G) (heq : ∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y) :
    SliceCCInfOnHalfSpace f := by
  refine ⟨?_, fun r hr => ?_⟩
  · have hfn : (fun w : C87.ChartSpace n => if w.2 < 0 then f w else 0) =
        fun w => if w.2 < 0 then G w else 0 := funext fun w => by
      by_cases hw : w.2 < 0 <;> simp [hw, heq w]
    rw [hfn]; exact hG.1
  · have hs : (fun x' => f (x', r)) = fun x' => G (x', r) := funext fun x' => heq (x', r) hr
    rw [hs]; exact hG.2 r hr

private lemma tanBesselL2_eq_of_eqOn_halfSpace {n : ℕ} (t δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : t ≤ (2 * m : ℝ)) {f G : C87.ChartSpace n → ℂ} (hG : SliceCCInfOnHalfSpace G)
    (heq : ∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    TangentialBesselOp.tanBesselL2 t δ m f y = TangentialBesselOp.tanBesselL2 t δ m G y := by
  have hf := sliceCCInf_congr_halfSpace hG heq
  obtain ⟨_, _, heq_f, _, _⟩ := tanBesselL2_slice_props hf hδ m hm y.2 hy
  obtain ⟨_, _, heq_G, _, _⟩ := tanBesselL2_slice_props hG hδ m hm y.2 hy
  have h1 := heq_f y.1
  have h2 := heq_G y.1
  have hfG : (fun z' => f (z', y.2)) = fun z' => G (z', y.2) := funext fun z' => heq (z', y.2) hy
  simp only [Prod.mk.eta] at h1 h2
  rw [h1, h2, hfG]

private lemma partialChart_tanBesselL2_of_schwartz_eqOn {n : ℕ}
    (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {f G : C87.ChartSpace n → ℂ} (hG_cd : ContDiff ℝ ∞ G) (hG_cs : HasCompactSupport G)
    (heq : ∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y)
    (μ : Fin (2 * n)) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    C87.partialChart μ (TangentialBesselOp.tanBesselL2 t δ m f) y =
      TangentialBesselOp.tanBesselL2 t δ m (C87.partialChart μ G) y := by
  let g := hG_cs.toSchwartzMap hG_cd
  have hg_coe : (g : C87.ChartSpace n → ℂ) = G := rfl
  have hG_slice := sliceCCInf_of_contDiff_hasCompactSupport hG_cd hG_cs
  have hf_slice := sliceCCInf_congr_halfSpace hG_slice heq
  have h_eq_mult : ∀ w : C87.ChartSpace n, w.2 < 0 →
      TangentialBesselOp.tanBesselL2 t δ m f w =
        TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol t δ m) g w := by
    intro w hw
    rw [tanBesselL2_eq_of_eqOn_halfSpace t δ m hδ hm hG_slice heq hw]
    obtain ⟨_, _, hT_eq, _, _⟩ := tanBesselL2_slice_props hG_slice hδ m hm w.2 hw
    have h1 := hT_eq w.1
    simp only [Prod.mk.eta] at h1
    rw [h1, tangentialMultFn_eq_fourierInvHat]
    rfl
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  have hev : TangentialBesselOp.tanBesselL2 t δ m f =ᶠ[𝓝 y]
      TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol t δ m) g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, h_eq_mult⟩
  have hm_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le m
  have hfd_mult := TangentialMultiplier.fderiv_tangentialMultFn_apply hm_tg g y (C87.chartBasisVec n μ)
  unfold C87.partialChart
  rw [hev.fderiv_eq, hfd_mult, tangentialMultFn_eq_fourierInvHat]
  have hGd_cd : ContDiff ℝ ∞ (C87.partialChart μ G) :=
    (hG_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hGd_cs : HasCompactSupport (C87.partialChart μ G) := by
    refine HasCompactSupport.of_support_subset_isCompact hG_cs.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport G)ᶜ, (isClosed_tsupport G).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [C87.partialChart, hev0.fderiv_eq])
  have hGd_slice := sliceCCInf_of_contDiff_hasCompactSupport hGd_cd hGd_cs
  obtain ⟨_, _, hGd_eq, _, _⟩ := tanBesselL2_slice_props hGd_slice hδ m hm y.2 hy
  have h2 := hGd_eq y.1
  simp only [Prod.mk.eta] at h2
  change fourierInvHat (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
      fourierHat (fun z' => C87.partialChart μ G (z', y.2)) ξ) y.1 =
    TangentialBesselOp.tanBesselL2 t δ m (C87.partialChart μ G) y
  exact h2.symm

private lemma chartTanDeriv_eq_coordDeriv_of_contDiff {n : ℕ}
    (i : Fin (2 * n - 1)) {G : C87.ChartSpace n → ℂ} (hG_cd : ContDiff ℝ ∞ G)
    (x' : C87.TangentialSpace (2 * n - 1)) (r : ℝ) :
    BoundaryCoords.chartTanDeriv i G (x', r) = coordDeriv i (fun z' => G (z', r)) x' := by
  unfold BoundaryCoords.chartTanDeriv C87.partialChart coordDeriv
  have hb : C87.chartBasisVec n ⟨i.1, by have := i.isLt; omega⟩ = (EuclideanSpace.single i 1, 0) := by
    simp [C87.chartBasisVec, i.isLt]
  rw [hb]
  let inc : C87.TangentialSpace (2 * n - 1) → C87.ChartSpace n := fun z' => (z', r)
  have hinc : HasFDerivAt inc ((ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ)) x' :=
    (hasFDerivAt_id x').prodMk (hasFDerivAt_const r x')
  have hG_da : DifferentiableAt ℝ G (x', r) := (hG_cd.differentiable (by simp)) (x', r)
  have hcomp := hG_da.hasFDerivAt.comp x' hinc
  change (fderiv ℝ G (x', r)) (EuclideanSpace.single i 1, 0) =
    (fderiv ℝ (G ∘ inc) x') (EuclideanSpace.single i 1)
  rw [hcomp.fderiv]
  simp [ContinuousLinearMap.comp_apply]

private lemma memLp_tanBesselL2_of_eqOn_halfSpace {n : ℕ} (t : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {f G : C87.ChartSpace n → ℂ}
    (hG_cd : ContDiff ℝ ∞ G) (hG_cs : HasCompactSupport G)
    (heq : ∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y) :
    MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
      MemLp (TangentialBesselOp.tanBesselL2 t δ m f) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ∂volume < ⊤ := by
  have hG_mem : MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hG_cd.continuous.memLp_of_hasCompactSupport hG_cs : MemLp G 2 volume).restrict _
  have hf_ae : f =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)] G := by
    filter_upwards [ae_restrict_mem (measurableSet_halfSpaceOpen n)] with y hy
    exact heq y hy
  have hf_mem : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := hG_mem.ae_eq hf_ae.symm
  have htan := memLp_tanBesselL2_halfSpace t m hm hδ hf_mem
  have hlt : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ∂volume < ⊤ := by
    have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      htan.1.aestronglyMeasurable).mp htan.1.eLpNorm_lt_top
    simpa using h2
  exact ⟨hf_mem, htan.1, hlt⟩

private lemma tanBesselL2_halfSpace_congr_eqOn {n : ℕ} (t δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : t ≤ (2 * m : ℝ)) {f G : C87.ChartSpace n → ℂ} (hG : SliceCCInfOnHalfSpace G)
    (heq : ∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ∂volume =
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m G y‖ₑ ^ 2 ∂volume := by
  refine setLIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
  rw [tanBesselL2_eq_of_eqOn_halfSpace t δ m hδ hm hG heq hy]

private lemma aesm_tanBesselL2_halfSpace {n : ℕ} {t δ : ℝ} (m : ℕ) (ht : t ≤ (2 * m : ℝ))
    (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ} (hf_mem : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    AEStronglyMeasurable (TangentialBesselOp.tanBesselL2 t δ m f)
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
  (memLp_tanBesselL2_halfSpace t m ht hδ hf_mem).1.aestronglyMeasurable

private lemma aemeasurable_slice_normSq_tanBessel {n : ℕ} {t δ : ℝ} (m : ℕ) (ht : t ≤ (2 * m : ℝ))
    (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ} (hf_mem : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    AEMeasurable (fun r : ℝ =>
        ∫⁻ x' : C87.TangentialSpace (2 * n - 1), ‖TangentialBesselOp.tanBesselL2 t δ m f (x', r)‖ₑ ^ 2 ∂volume)
      (volume.restrict (Set.Iio (0 : ℝ))) := by
  have hm : AEMeasurable (fun p : C87.TangentialSpace (2 * n - 1) × ℝ =>
        ‖TangentialBesselOp.tanBesselL2 t δ m f p‖ₑ ^ 2)
      ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod (volume.restrict (Set.Iio (0 : ℝ)))) := by
    rw [← volume_restrict_halfSpaceOpen]
    exact (aesm_tanBesselL2_halfSpace m ht hδ hf_mem).enorm.pow_const 2
  have hswap : AEMeasurable (fun q : ℝ × C87.TangentialSpace (2 * n - 1) =>
        ‖TangentialBesselOp.tanBesselL2 t δ m f (q.2, q.1)‖ₑ ^ 2)
      ((volume.restrict (Set.Iio (0 : ℝ))).prod (volume : Measure (C87.TangentialSpace (2 * n - 1)))) :=
    hm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  exact hswap.lintegral_prod_right'

private lemma aemeasurable_slice_normSq_direct {n : ℕ} {G : C87.ChartSpace n → ℂ}
    (hG_mem : MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    AEMeasurable (fun r : ℝ =>
        ∫⁻ x' : C87.TangentialSpace (2 * n - 1), ‖G (x', r)‖ₑ ^ 2 ∂volume)
      (volume.restrict (Set.Iio (0 : ℝ))) := by
  have hm : AEMeasurable (fun p : C87.TangentialSpace (2 * n - 1) × ℝ => ‖G p‖ₑ ^ 2)
      ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod (volume.restrict (Set.Iio (0 : ℝ)))) := by
    rw [← volume_restrict_halfSpaceOpen]
    exact hG_mem.aestronglyMeasurable.enorm.pow_const 2
  have hswap : AEMeasurable (fun q : ℝ × C87.TangentialSpace (2 * n - 1) => ‖G (q.2, q.1)‖ₑ ^ 2)
      ((volume.restrict (Set.Iio (0 : ℝ))).prod (volume : Measure (C87.TangentialSpace (2 * n - 1)))) :=
    hm.comp_quasiMeasurePreserving Measure.measurePreserving_swap.quasiMeasurePreserving
  exact hswap.lintegral_prod_right'

private lemma memLp_mul_bounded {n : ℕ} {ψ f : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hf_mem : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    MemLp (fun y => ψ y * f y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
  obtain ⟨B, hB⟩ := hψ_cs.exists_bound_of_continuous hψ_cd.continuous
  refine hf_mem.of_le_mul (c := B) (hψ_cd.continuous.aestronglyMeasurable.mul hf_mem.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)

private lemma tanBesselL2_halfSpace_mono_le {n : ℕ} {s t δ : ℝ} (hst : s ≤ t)
    (m : ℕ) (ht : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : SliceCCInfOnHalfSpace f) (hf_mem : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2 ∂volume ≤
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ∂volume := by
  have hsm : s ≤ (2 * m : ℝ) := hst.trans ht
  rw [lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hsm hδ hf_mem).enorm.pow_const 2),
    lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m ht hδ hf_mem).enorm.pow_const 2)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
  have hr_lt : r < 0 := hr
  obtain ⟨_, _, _, _, hs_eq⟩ := tanBesselL2_slice_props hf hδ m hsm r hr_lt
  obtain ⟨_, _, _, _, ht_eq⟩ := tanBesselL2_slice_props hf hδ m ht r hr_lt
  rw [hs_eq, ht_eq]
  refine lintegral_mono fun ξ => ?_
  rw [enorm_mul, enorm_mul, mul_pow, mul_pow]
  gcongr
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (tanRegSymbol_mono_le hst m hδ.le ξ)

private lemma tanBesselL2_halfSpace_mul_le {n : ℕ} {ψ : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * f z) y‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ∂volume := by
  obtain ⟨C, hC0, hC⟩ := tanBesselL2_slice_mul_le hψ_cd hψ_cs t m hm
  refine ⟨C, hC0, fun {δ} hδ {f} hf hf_mem => ?_⟩
  have hpf_mem := memLp_mul_bounded hψ_cd hψ_cs hf_mem
  rw [lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hm hδ hpf_mem).enorm.pow_const 2),
    lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hm hδ hf_mem).enorm.pow_const 2),
    ← lintegral_const_mul'' _ (aemeasurable_slice_normSq_tanBessel m hm hδ hf_mem)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
  exact hC hδ hf hr

private lemma tanBesselL2_halfSpace_comm_le {n : ℕ} {a : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖a y * TangentialBesselOp.tanBesselL2 t δ m f y -
              TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * f z) y‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m f y‖ₑ ^ 2 ∂volume := by
  obtain ⟨C, hC0, hC⟩ := tanBesselL2_slice_comm_le ha_cd ha_cs t m hm
  refine ⟨C, hC0, fun {δ} hδ {f} hf hf_mem => ?_⟩
  have haf_mem := memLp_mul_bounded ha_cd ha_cs hf_mem
  have htf_mem := (memLp_tanBesselL2_halfSpace t m hm hδ hf_mem).1
  have hatf_mem := memLp_mul_bounded ha_cd ha_cs htf_mem
  have htaf_mem := (memLp_tanBesselL2_halfSpace t m hm hδ haf_mem).1
  have hdiff_asm : AEStronglyMeasurable (fun y => a y * TangentialBesselOp.tanBesselL2 t δ m f y -
      TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * f z) y)
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    hatf_mem.aestronglyMeasurable.sub htaf_mem.aestronglyMeasurable
  rw [lintegral_halfSpace_eq_slice (hdiff_asm.enorm.pow_const 2),
    lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m (by linarith) hδ hf_mem).enorm.pow_const 2),
    ← lintegral_const_mul'' _ (aemeasurable_slice_normSq_tanBessel m (by linarith) hδ hf_mem)]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
  exact hC hδ hf hr

private lemma tanBesselL2_halfSpace_chartTanDeriv_le {n : ℕ} {ψ : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (i : Fin (2 * n - 1)) (t : ℝ) (m : ℕ) (hm1 : t + 1 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {G : C87.ChartSpace n → ℂ},
      ContDiff ℝ ∞ G → HasCompactSupport G →
        ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * BoundaryCoords.chartTanDeriv i G z) y‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖TangentialBesselOp.tanBesselL2 (t + 1) δ m G y‖ₑ ^ 2 ∂volume := by
  have hm : t ≤ (2 * m : ℝ) := by linarith
  obtain ⟨C, hC0, hC⟩ := tanBesselL2_halfSpace_mul_le hψ_cd hψ_cs t m hm
  refine ⟨C, hC0, fun {δ} hδ {G} hG_cd hG_cs => ?_⟩
  have hGd_cd : ContDiff ℝ ∞ (BoundaryCoords.chartTanDeriv i G) := by
    unfold BoundaryCoords.chartTanDeriv C87.partialChart
    exact (hG_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hGd_cs : HasCompactSupport (BoundaryCoords.chartTanDeriv i G) := by
    refine HasCompactSupport.of_support_subset_isCompact hG_cs.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport G)ᶜ, (isClosed_tsupport G).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [BoundaryCoords.chartTanDeriv, C87.partialChart, hev0.fderiv_eq])
  have hGd_slice := sliceCCInf_of_contDiff_hasCompactSupport hGd_cd hGd_cs
  have hGd_mem : MemLp (BoundaryCoords.chartTanDeriv i G) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hGd_cd.continuous.memLp_of_hasCompactSupport hGd_cs : MemLp _ 2 volume).restrict _
  have hG_slice := sliceCCInf_of_contDiff_hasCompactSupport hG_cd hG_cs
  have hG_mem : MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hG_cd.continuous.memLp_of_hasCompactSupport hG_cs : MemLp _ 2 volume).restrict _
  have h_int_le : ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 t δ m (BoundaryCoords.chartTanDeriv i G) y‖ₑ ^ 2 ∂volume ≤
      ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 (t + 1) δ m G y‖ₑ ^ 2 ∂volume := by
    rw [lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hm hδ hGd_mem).enorm.pow_const 2),
      lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hm1 hδ hG_mem).enorm.pow_const 2)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
    have hr_lt : r < 0 := hr
    obtain ⟨_, _, _, _, hL⟩ := tanBesselL2_slice_props hGd_slice hδ m hm r hr_lt
    obtain ⟨_, _, _, _, hR⟩ := tanBesselL2_slice_props hG_slice hδ m hm1 r hr_lt
    rw [hL, hR]
    refine lintegral_mono fun ξ => ?_
    have hcd_r : ContDiff ℝ ∞ (fun z' => G (z', r)) := hG_cd.comp (contDiff_id.prodMk contDiff_const)
    obtain ⟨R, hRb⟩ := (hG_cs.image continuous_fst).isBounded.subset_closedBall (0 : C87.TangentialSpace (2 * n - 1))
    have hcs_r : HasCompactSupport (fun z' => G (z', r)) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' =>
        hRb ⟨(x', r), subset_tsupport G hx', rfl⟩
    have hderiv_r : (fun z' => BoundaryCoords.chartTanDeriv i G (z', r)) = coordDeriv i (fun z' => G (z', r)) :=
      funext fun z' => chartTanDeriv_eq_coordDeriv_of_contDiff i hG_cd z' r
    dsimp only
    rw [hderiv_r, fourierHat_coordDeriv_of_smooth_compact hcd_r hcs_r i ξ,
      show TangentialBesselOp.tanRegSymbol t δ m ξ * (Complex.I * ↑(ξ.ofLp i) * fourierHat (fun z' => G (z', r)) ξ) =
        (Complex.I * ↑(ξ.ofLp i) * TangentialBesselOp.tanRegSymbol t δ m ξ) * fourierHat (fun z' => G (z', r)) ξ by ring,
      enorm_mul (Complex.I * ↑(ξ.ofLp i) * TangentialBesselOp.tanRegSymbol t δ m ξ),
      enorm_mul (TangentialBesselOp.tanRegSymbol (t + 1) δ m ξ)]
    have hnorm_coord : ‖Complex.I * (ξ.ofLp i : ℂ)‖ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have hi : |ξ.ofLp i| ≤ ‖ξ‖ := by simpa using PiLp.norm_apply_le ξ i
      calc |ξ.ofLp i| ≤ ‖ξ‖ := hi
        _ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
        _ = (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hsym : TangentialBesselOp.tanRegSymbol (t + 1) δ m ξ =
        ((1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) * TangentialBesselOp.tanRegSymbol t δ m ξ := by
      rw [tanRegSymbol_eq_rpow_mul (t + 1) t δ m ξ]; simp
    have hsym_le : ‖Complex.I * ↑(ξ.ofLp i) * TangentialBesselOp.tanRegSymbol t δ m ξ‖ₑ ≤
        ‖TangentialBesselOp.tanRegSymbol (t + 1) δ m ξ‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖Complex.I * ↑(ξ.ofLp i) * TangentialBesselOp.tanRegSymbol t δ m ξ‖
          = ‖Complex.I * ↑(ξ.ofLp i)‖ * ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ := norm_mul _ _
        _ ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖TangentialBesselOp.tanRegSymbol t δ m ξ‖ := by gcongr
        _ = ‖TangentialBesselOp.tanRegSymbol (t + 1) δ m ξ‖ := by
            rw [hsym, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
  refine (hC hδ hGd_slice hGd_mem).trans ?_
  gcongr

private lemma tanBesselL2_halfSpace_symm_real {n : ℕ} (t δ : ℝ) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {χ : C87.ChartSpace n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    {f g : C87.ChartSpace n → ℂ}
    (hf_mem : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hg_mem : MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    let T_tan : (C87.ChartSpace n → ℂ) → (C87.ChartSpace n → ℂ) :=
      fun h y => (χ y : ℂ) * TangentialBesselOp.tanBesselL2 t δ m (fun w => (χ w : ℂ) * h w) y
    ∫ y in C83.W9.HalfSpaceOpen n, f y * starRingEnd ℂ (T_tan g y) =
      ∫ y in C83.W9.HalfSpaceOpen n, T_tan f y * starRingEnd ℂ (g y) := by
  intro T_tan
  let χC : C87.ChartSpace n → ℂ := fun y => (χ y : ℂ)
  have hχC_cd : ContDiff ℝ ∞ χC := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hχC_cs : HasCompactSupport χC := hχ_cs.comp_left Complex.ofReal_zero
  have hχf_mem : MemLp (fun y => (χ y : ℂ) * f y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hχC_cd hχC_cs hf_mem
  have hχg_mem : MemLp (fun y => (χ y : ℂ) * g y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hχC_cd hχC_cs hg_mem
  have hsym := TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hχf_mem hχg_mem
  have hLHS : (∫ y in C83.W9.HalfSpaceOpen n, f y * starRingEnd ℂ (T_tan g y)) =
      ∫ y in C83.W9.HalfSpaceOpen n, ((χ y : ℂ) * f y) *
        starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m (fun w => (χ w : ℂ) * g w) y) := by
    refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y _ => ?_
    dsimp [T_tan]
    rw [map_mul, Complex.conj_ofReal]
    ring
  have hRHS : (∫ y in C83.W9.HalfSpaceOpen n, T_tan f y * starRingEnd ℂ (g y)) =
      ∫ y in C83.W9.HalfSpaceOpen n, TangentialBesselOp.tanBesselL2 t δ m (fun w => (χ w : ℂ) * f w) y *
        starRingEnd ℂ ((χ y : ℂ) * g y) := by
    refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y _ => ?_
    dsimp [T_tan]
    rw [map_mul, Complex.conj_ofReal]
    ring
  rw [hLHS, hRHS, hsym]

private lemma lintegral_slice_holder {n : ℕ} {A : C87.ChartSpace n → ℂ}
    (hA_int : IntegrableOn A (C83.W9.HalfSpaceOpen n) volume)
    {Fsq Gsq : ℝ → ℝ≥0∞}
    (hF_meas : AEMeasurable Fsq (volume.restrict (Set.Iio (0 : ℝ))))
    (hG_meas : AEMeasurable Gsq (volume.restrict (Set.Iio (0 : ℝ))))
    (h_slice : ∀ r : ℝ, r < 0 →
      ‖∫ x' : C87.TangentialSpace (2 * n - 1), A (x', r) ∂volume‖ₑ ≤
        (Fsq r) ^ (1 / 2 : ℝ) * (Gsq r) ^ (1 / 2 : ℝ)) :
    ‖∫ y in C83.W9.HalfSpaceOpen n, A y ∂volume‖ₑ ≤
      (∫⁻ r in Set.Iio (0 : ℝ), Fsq r ∂volume) ^ (1 / 2 : ℝ) *
        (∫⁻ r in Set.Iio (0 : ℝ), Gsq r ∂volume) ^ (1 / 2 : ℝ) := by
  rw [setIntegral_halfSpace_eq_slice hA_int]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have hmono : (∫⁻ r in Set.Iio (0 : ℝ), ‖∫ x' : C87.TangentialSpace (2 * n - 1), A (x', r) ∂volume‖ₑ) ≤
      ∫⁻ r in Set.Iio (0 : ℝ), (Fsq r) ^ (1 / 2 : ℝ) * (Gsq r) ^ (1 / 2 : ℝ) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with r hr
    exact h_slice r hr
  refine hmono.trans ?_
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Set.Iio (0 : ℝ)))
    (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
    (hF_meas.pow_const (1 / 2 : ℝ)) (hG_meas.pow_const (1 / 2 : ℝ))
  simp_rw [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hholder
  exact hholder

private lemma inner_halfSpace_ratio_mul_direct {n : ℕ} (r_prev s : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (hs_le : s ≤ r_prev)
    (ψ : C87.ChartSpace n → ℂ) (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {F G : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ‖∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (ψ y * TangentialBesselOp.tanBesselL2 s δ m G y) ∂volume‖ₑ ≤
          (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖G y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := inner_halfSpace_ratio_mul_slice r_prev s m hrp ψ hψ_cd hψ_cs
  refine ⟨C, hC0, fun {δ} hδ {F} {G} hF hF_mem hG hG_mem => ?_⟩
  have hTG_mem := (memLp_tanBesselL2_halfSpace s m hsm hδ hG_mem).1
  have hψTG_mem := memLp_mul_bounded hψ_cd hψ_cs hTG_mem
  have hA_int : IntegrableOn (fun y => F y * starRingEnd ℂ (ψ y * TangentialBesselOp.tanBesselL2 s δ m G y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hF_mem.integrable_mul
      ((hψTG_mem.star).ae_eq (Filter.Eventually.of_forall fun y => by simp))
  have hhol := lintegral_slice_holder hA_int
    (aemeasurable_slice_normSq_tanBessel m hrp hδ hF_mem)
    ((aemeasurable_slice_normSq_direct hG_mem).const_mul (ENNReal.ofReal C))
    (fun r hr => by
      have hG_bound : ∫⁻ η : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ^ 2 *
              ‖fourierHat (fun z' => G (z', r)) η‖ₑ ^ 2 ∂dbarMeasureE (C87.TangentialSpace (2 * n - 1)) ≤
          ∫⁻ x' : C87.TangentialSpace (2 * n - 1), ‖G (x', r)‖ₑ ^ 2 ∂volume := by
        obtain ⟨hG_cd, hG_cs⟩ := hG.2 r hr
        let E := C87.TangentialSpace (2 * n - 1)
        let μ := dbarMeasureE E
        have hG_int := integrable_of_contDiff_hasCompactSupport hG_cd hG_cs
        have hG_hat_int := integrable_fourierHat_of_smooth_compact hG_cd hG_cs
        have hG_hat_mem2 : MemLp (fourierHat (fun z' : E => G (z', r))) 2 μ :=
          memLp_two_fourierHat_of_integrable hG_int (memLp_two_of_contDiff_hasCompactSupport hG_cd hG_cs)
        have hinv : (fun x' : E => G (x', r)) = fourierInvHat (fourierHat (fun z' : E => G (z', r))) :=
          funext fun x' => (fourierInvHat_fourierHat_eq_of_smooth_compact hG_cd hG_cs x').symm
        calc ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ^ 2 *
                ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ
            ≤ ∫⁻ η : E, 1 * ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ := by
              refine lintegral_mono fun η => ?_
              have hle1 : (1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖η‖]) (by linarith)
              have hpow1 : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ≤ 1 := by
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hle1
              have hsq1 : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ^ 2 ≤ 1 := by
                simpa using pow_le_pow_left' hpow1 2
              gcongr
          _ = ∫⁻ η : E, ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ := by simp
          _ = ∫⁻ x' : E, ‖G (x', r)‖ₑ ^ 2 ∂volume := by
              have hpl := (lintegral_enorm_sq_fourierInvHat_eq hG_hat_int hG_hat_mem2).2
              rw [← hinv] at hpl
              exact hpl.symm
      refine (hC hδ hF hG hsm hr).trans ?_
      gcongr)
  refine hhol.trans_eq ?_
  rw [lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hrp hδ hF_mem).enorm.pow_const 2),
    lintegral_halfSpace_eq_slice (hG_mem.aestronglyMeasurable.enorm.pow_const 2),
    lintegral_const_mul'' _ (aemeasurable_slice_normSq_direct hG_mem)]

private lemma inner_halfSpace_ratio_mul_tanBessel {n : ℕ} (r_prev s t : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (htm : t ≤ (2 * m : ℝ))
    (htot : t + (s - r_prev) ≤ (2 * m : ℝ))
    (ψ ϕ : C87.ChartSpace n → ℂ)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {F G f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      (∀ y : C87.ChartSpace n, y.2 < 0 → G y = ϕ y * TangentialBesselOp.tanBesselL2 t δ m f y) →
        ‖∫ y in C83.W9.HalfSpaceOpen n,
            F y * starRingEnd ℂ (ψ y * TangentialBesselOp.tanBesselL2 s δ m G y) ∂volume‖ₑ ≤
          (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m f y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := inner_halfSpace_ratio_mul_slice r_prev s m hrp ψ hψ_cd hψ_cs
  obtain ⟨C₂, hC₂0, hC₂⟩ := weighted_rpow_fourierHat_mul_tanBessel_slice hϕ_cd hϕ_cs (s - r_prev) t m htm
  refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun {δ} hδ {F} {G} {f} hF hF_mem hG hG_mem hf hf_mem hG_eq => ?_⟩
  have hTG_mem := (memLp_tanBesselL2_halfSpace s m hsm hδ hG_mem).1
  have hψTG_mem := memLp_mul_bounded hψ_cd hψ_cs hTG_mem
  have hA_int : IntegrableOn (fun y => F y * starRingEnd ℂ (ψ y * TangentialBesselOp.tanBesselL2 s δ m G y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hF_mem.integrable_mul
      ((hψTG_mem.star).ae_eq (Filter.Eventually.of_forall fun y => by simp))
  have hhol := lintegral_slice_holder hA_int
    (aemeasurable_slice_normSq_tanBessel m hrp hδ hF_mem)
    ((aemeasurable_slice_normSq_tanBessel m htot hδ hf_mem).const_mul (ENNReal.ofReal (C₁ * C₂)))
    (fun r hr => by
      have hG_bound : ENNReal.ofReal C₁ * ∫⁻ η : C87.TangentialSpace (2 * n - 1),
              ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ^ 2 *
                ‖fourierHat (fun z' => G (z', r)) η‖ₑ ^ 2 ∂dbarMeasureE (C87.TangentialSpace (2 * n - 1)) ≤
            ENNReal.ofReal (C₁ * C₂) * ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
              ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m f (x', r)‖ₑ ^ 2 ∂volume := by
        have heq_hat : (fun z' => G (z', r)) = fun z' => ϕ (z', r) * TangentialBesselOp.tanBesselL2 t δ m f (z', r) :=
          funext fun z' => hG_eq (z', r) hr
        rw [heq_hat]
        have hstep := hC₂ hδ hf hr
        calc ENNReal.ofReal C₁ * ∫⁻ η : C87.TangentialSpace (2 * n - 1),
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - r_prev) / 2)) ^ 2 *
                  ‖fourierHat (fun x' => ϕ (x', r) * TangentialBesselOp.tanBesselL2 t δ m f (x', r)) η‖ₑ ^ 2
                    ∂dbarMeasureE (C87.TangentialSpace (2 * n - 1))
            ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
                ‖TangentialBesselOp.tanRegSymbol (t + (s - r_prev)) δ m ζ *
                  fourierHat (fun z' => f (z', r)) ζ‖ₑ ^ 2 ∂dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
              gcongr
          _ = ENNReal.ofReal (C₁ * C₂) * ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
                ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m f (x', r)‖ₑ ^ 2 ∂volume := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁0,
                (tanBesselL2_slice_props hf hδ m htot r hr).2.2.2.2]
      refine (hC₁ hδ hF hG hsm hr).trans ?_
      gcongr)
  refine hhol.trans_eq ?_
  rw [lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hrp hδ hF_mem).enorm.pow_const 2),
    lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m htot hδ hf_mem).enorm.pow_const 2),
    lintegral_const_mul'' _ (aemeasurable_slice_normSq_tanBessel m htot hδ hf_mem)]

private lemma inner_halfSpace_ratio_comm_direct {n : ℕ} (r_prev s : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (hs_le : s - 1 ≤ r_prev)
    (a : C87.ChartSpace n → ℂ) (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {F G : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ‖∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G y -
            TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G w) y) ∂volume‖ₑ ≤
          (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖G y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C, hC0, hC⟩ := inner_halfSpace_ratio_comm_slice r_prev s m hrp a ha_cd ha_cs
  refine ⟨C, hC0, fun {δ} hδ {F} {G} hF hF_mem hG hG_mem => ?_⟩
  have haG_mem := memLp_mul_bounded ha_cd ha_cs hG_mem
  have hTG_mem := (memLp_tanBesselL2_halfSpace s m hsm hδ hG_mem).1
  have haTG_mem := memLp_mul_bounded ha_cd ha_cs hTG_mem
  have hTaG_mem := (memLp_tanBesselL2_halfSpace s m hsm hδ haG_mem).1
  have hA_int : IntegrableOn (fun y => F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G y -
      TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G w) y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hF_mem.integrable_mul
      (((haTG_mem.sub hTaG_mem).star).ae_eq (Filter.Eventually.of_forall fun y => by simp))
  have hhol := lintegral_slice_holder hA_int
    (aemeasurable_slice_normSq_tanBessel m hrp hδ hF_mem)
    ((aemeasurable_slice_normSq_direct hG_mem).const_mul (ENNReal.ofReal C))
    (fun r hr => by
      have hG_bound : ∫⁻ η : C87.TangentialSpace (2 * n - 1),
            ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
              ‖fourierHat (fun z' => G (z', r)) η‖ₑ ^ 2 ∂dbarMeasureE (C87.TangentialSpace (2 * n - 1)) ≤
          ∫⁻ x' : C87.TangentialSpace (2 * n - 1), ‖G (x', r)‖ₑ ^ 2 ∂volume := by
        obtain ⟨hG_cd, hG_cs⟩ := hG.2 r hr
        let E := C87.TangentialSpace (2 * n - 1)
        let μ := dbarMeasureE E
        have hG_int := integrable_of_contDiff_hasCompactSupport hG_cd hG_cs
        have hG_hat_int := integrable_fourierHat_of_smooth_compact hG_cd hG_cs
        have hG_hat_mem2 : MemLp (fourierHat (fun z' : E => G (z', r))) 2 μ :=
          memLp_two_fourierHat_of_integrable hG_int (memLp_two_of_contDiff_hasCompactSupport hG_cd hG_cs)
        have hinv : (fun x' : E => G (x', r)) = fourierInvHat (fourierHat (fun z' : E => G (z', r))) :=
          funext fun x' => (fourierInvHat_fourierHat_eq_of_smooth_compact hG_cd hG_cs x').symm
        calc ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
                ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ
            ≤ ∫⁻ η : E, 1 * ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ := by
              refine lintegral_mono fun η => ?_
              have hle1 : (1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg ‖η‖]) (by linarith)
              have hpow1 : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ≤ 1 := by
                rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hle1
              have hsq1 : ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 ≤ 1 := by
                simpa using pow_le_pow_left' hpow1 2
              gcongr
          _ = ∫⁻ η : E, ‖fourierHat (fun z' : E => G (z', r)) η‖ₑ ^ 2 ∂μ := by simp
          _ = ∫⁻ x' : E, ‖G (x', r)‖ₑ ^ 2 ∂volume := by
              have hpl := (lintegral_enorm_sq_fourierInvHat_eq hG_hat_int hG_hat_mem2).2
              rw [← hinv] at hpl
              exact hpl.symm
      refine (hC hδ hF hG hsm hr).trans ?_
      gcongr)
  refine hhol.trans_eq ?_
  rw [lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hrp hδ hF_mem).enorm.pow_const 2),
    lintegral_halfSpace_eq_slice (hG_mem.aestronglyMeasurable.enorm.pow_const 2),
    lintegral_const_mul'' _ (aemeasurable_slice_normSq_direct hG_mem)]

private lemma inner_halfSpace_ratio_comm_tanBessel {n : ℕ} (r_prev s t : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (htm : t ≤ (2 * m : ℝ))
    (htot : t + (s - 1 - r_prev) ≤ (2 * m : ℝ))
    (a ϕ : C87.ChartSpace n → ℂ)
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {F G f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      (∀ y : C87.ChartSpace n, y.2 < 0 → G y = ϕ y * TangentialBesselOp.tanBesselL2 t δ m f y) →
        ‖∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G y -
            TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G w) y) ∂volume‖ₑ ≤
          (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖TangentialBesselOp.tanBesselL2 (t + (s - 1 - r_prev)) δ m f y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := inner_halfSpace_ratio_comm_slice r_prev s m hrp a ha_cd ha_cs
  obtain ⟨C₂, hC₂0, hC₂⟩ := weighted_rpow_fourierHat_mul_tanBessel_slice hϕ_cd hϕ_cs (s - 1 - r_prev) t m htm
  refine ⟨C₁ * C₂, mul_nonneg hC₁0 hC₂0, fun {δ} hδ {F} {G} {f} hF hF_mem hG hG_mem hf hf_mem hG_eq => ?_⟩
  have haG_mem := memLp_mul_bounded ha_cd ha_cs hG_mem
  have hTG_mem := (memLp_tanBesselL2_halfSpace s m hsm hδ hG_mem).1
  have haTG_mem := memLp_mul_bounded ha_cd ha_cs hTG_mem
  have hTaG_mem := (memLp_tanBesselL2_halfSpace s m hsm hδ haG_mem).1
  have hA_int : IntegrableOn (fun y => F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G y -
      TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G w) y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hF_mem.integrable_mul
      (((haTG_mem.sub hTaG_mem).star).ae_eq (Filter.Eventually.of_forall fun y => by simp))
  have hhol := lintegral_slice_holder hA_int
    (aemeasurable_slice_normSq_tanBessel m hrp hδ hF_mem)
    ((aemeasurable_slice_normSq_tanBessel m htot hδ hf_mem).const_mul (ENNReal.ofReal (C₁ * C₂)))
    (fun r hr => by
      have hG_bound : ENNReal.ofReal C₁ * ∫⁻ η : C87.TangentialSpace (2 * n - 1),
              ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
                ‖fourierHat (fun z' => G (z', r)) η‖ₑ ^ 2 ∂dbarMeasureE (C87.TangentialSpace (2 * n - 1)) ≤
            ENNReal.ofReal (C₁ * C₂) * ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
              ‖TangentialBesselOp.tanBesselL2 (t + (s - 1 - r_prev)) δ m f (x', r)‖ₑ ^ 2 ∂volume := by
        have heq_hat : (fun z' => G (z', r)) = fun z' => ϕ (z', r) * TangentialBesselOp.tanBesselL2 t δ m f (z', r) :=
          funext fun z' => hG_eq (z', r) hr
        rw [heq_hat]
        have hstep := hC₂ hδ hf hr
        calc ENNReal.ofReal C₁ * ∫⁻ η : C87.TangentialSpace (2 * n - 1),
                ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
                  ‖fourierHat (fun x' => ϕ (x', r) * TangentialBesselOp.tanBesselL2 t δ m f (x', r)) η‖ₑ ^ 2
                    ∂dbarMeasureE (C87.TangentialSpace (2 * n - 1))
            ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal C₂ * ∫⁻ ζ : C87.TangentialSpace (2 * n - 1),
                ‖TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ *
                  fourierHat (fun z' => f (z', r)) ζ‖ₑ ^ 2 ∂dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
              gcongr
          _ = ENNReal.ofReal (C₁ * C₂) * ∫⁻ x' : C87.TangentialSpace (2 * n - 1),
                ‖TangentialBesselOp.tanBesselL2 (t + (s - 1 - r_prev)) δ m f (x', r)‖ₑ ^ 2 ∂volume := by
              rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁0,
                (tanBesselL2_slice_props hf hδ m htot r hr).2.2.2.2]
      refine (hC₁ hδ hF hG hsm hr).trans ?_
      gcongr)
  refine hhol.trans_eq ?_
  rw [lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hrp hδ hF_mem).enorm.pow_const 2),
    lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m htot hδ hf_mem).enorm.pow_const 2),
    lintegral_const_mul'' _ (aemeasurable_slice_normSq_tanBessel m htot hδ hf_mem)]

private lemma inner_halfSpace_ratio_comm_chartTanDeriv_split {n : ℕ} (r_prev s t : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (htm : t ≤ (2 * m : ℝ))
    (htot : t + (s - r_prev) ≤ (2 * m : ℝ))
    (i : Fin (2 * n - 1)) (a ψ₁ ψ₂ : C87.ChartSpace n → ℂ)
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hψ₁_cd : ContDiff ℝ ∞ ψ₁) (hψ₁_cs : HasCompactSupport ψ₁)
    (hψ₂_cd : ContDiff ℝ ∞ ψ₂) (hψ₂_cs : HasCompactSupport ψ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {F G_tot G_f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      SliceCCInfOnHalfSpace G_tot → MemLp G_tot 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ContDiff ℝ ∞ G_f → HasCompactSupport G_f →
      (∀ y : C87.ChartSpace n, y.2 < 0 →
        G_tot y = ψ₁ y * TangentialBesselOp.tanBesselL2 t δ m G_f y +
          ψ₂ y * TangentialBesselOp.tanBesselL2 t δ m (BoundaryCoords.chartTanDeriv i G_f) y) →
        ‖∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G_tot y -
            TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G_tot w) y) ∂volume‖ₑ ≤
          (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 r_prev δ m F y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
            (ENNReal.ofReal C * ∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := inner_halfSpace_ratio_comm_slice r_prev s m hrp a ha_cd ha_cs
  obtain ⟨C₂, hC₂0, hC₂⟩ := weighted_rpow_fourierHat_mul_tanBessel_slice hψ₁_cd hψ₁_cs (s - 1 - r_prev) t m htm
  obtain ⟨C₃, hC₃0, hC₃⟩ := weighted_rpow_fourierHat_mul_tanBessel_slice hψ₂_cd hψ₂_cs (s - 1 - r_prev) t m htm
  let C_tot : ℝ := C₁ * (4 * C₂ + 4 * C₃)
  refine ⟨C_tot, mul_nonneg hC₁0 (by positivity), fun {δ} hδ {F} {G_tot} {G_f} hF hF_mem hG hG_mem hGf_cd hGf_cs hG_eq => ?_⟩
  have hGf_slice := sliceCCInf_of_contDiff_hasCompactSupport hGf_cd hGf_cs
  have hGf_mem : MemLp G_f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hGf_cd.continuous.memLp_of_hasCompactSupport hGf_cs : MemLp _ 2 volume).restrict _
  have hGd_cd : ContDiff ℝ ∞ (BoundaryCoords.chartTanDeriv i G_f) := by
    unfold BoundaryCoords.chartTanDeriv C87.partialChart
    exact (hGf_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hGd_cs : HasCompactSupport (BoundaryCoords.chartTanDeriv i G_f) := by
    refine HasCompactSupport.of_support_subset_isCompact hGf_cs.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G_f =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport G_f)ᶜ, (isClosed_tsupport G_f).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [BoundaryCoords.chartTanDeriv, C87.partialChart, hev0.fderiv_eq])
  have hGd_slice := sliceCCInf_of_contDiff_hasCompactSupport hGd_cd hGd_cs
  have haG_mem := memLp_mul_bounded ha_cd ha_cs hG_mem
  have hTG_mem := (memLp_tanBesselL2_halfSpace s m hsm hδ hG_mem).1
  have haTG_mem := memLp_mul_bounded ha_cd ha_cs hTG_mem
  have hTaG_mem := (memLp_tanBesselL2_halfSpace s m hsm hδ haG_mem).1
  have hA_int : IntegrableOn (fun y => F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G_tot y -
      TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G_tot w) y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hF_mem.integrable_mul
      (((haTG_mem.sub hTaG_mem).star).ae_eq (Filter.Eventually.of_forall fun y => by simp))
  have hhol := lintegral_slice_holder hA_int
    (aemeasurable_slice_normSq_tanBessel m hrp hδ hF_mem)
    ((aemeasurable_slice_normSq_tanBessel m htot hδ hGf_mem).const_mul (ENNReal.ofReal C_tot))
    (fun r hr => by
      let E := C87.TangentialSpace (2 * n - 1)
      let μ := dbarMeasureE E
      let u₁ : E → ℂ := fun x' => ψ₁ (x', r) * TangentialBesselOp.tanBesselL2 t δ m G_f (x', r)
      let u₂ : E → ℂ := fun x' => ψ₂ (x', r) *
        TangentialBesselOp.tanBesselL2 t δ m (BoundaryCoords.chartTanDeriv i G_f) (x', r)
      have hu₁_int : Integrable u₁ volume := by
        obtain ⟨hgr_int, _, heq_T, _, _⟩ := tanBesselL2_slice_props hGf_slice hδ m htm r hr
        obtain ⟨hint, _, _, _, _, _, _⟩ := fourierHat_mul_fourierInvHat_eq_conv hψ₁_cd hψ₁_cs r hgr_int
        simpa only [u₁, heq_T] using hint
      have hu₂_int : Integrable u₂ volume := by
        obtain ⟨hgr_int, _, heq_T, _, _⟩ := tanBesselL2_slice_props hGd_slice hδ m htm r hr
        obtain ⟨hint, _, _, _, _, _, _⟩ := fourierHat_mul_fourierInvHat_eq_conv hψ₂_cd hψ₂_cs r hgr_int
        simpa only [u₂, heq_T] using hint
      have heq_sum : (fun x' => G_tot (x', r)) = fun x' => u₁ x' + u₂ x' :=
        funext fun x' => hG_eq (x', r) hr
      have hhat_add : ∀ η : E, fourierHat (fun z' => G_tot (z', r)) η = fourierHat u₁ η + fourierHat u₂ η := by
        intro η
        rw [heq_sum]
        unfold fourierHat
        have hm1 : Integrable (fun x' => Complex.exp (-Complex.I * ↑(inner ℝ x' η)) * u₁ x') volume := by
          refine Integrable.mono' hu₁_int.norm ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
            hu₁_int.aestronglyMeasurable) ?_
          filter_upwards with x'
          rw [norm_mul, show (-Complex.I * ↑(inner ℝ x' η)) = ↑(-inner ℝ x' η) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        have hm2 : Integrable (fun x' => Complex.exp (-Complex.I * ↑(inner ℝ x' η)) * u₂ x') volume := by
          refine Integrable.mono' hu₂_int.norm ((Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul
            hu₂_int.aestronglyMeasurable) ?_
          filter_upwards with x'
          rw [norm_mul, show (-Complex.I * ↑(inner ℝ x' η)) = ↑(-inner ℝ x' η) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_mul]
        simp_rw [mul_add]
        exact integral_add hm1 hm2
      have hI1 : ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
              ‖fourierHat u₁ η‖ₑ ^ 2 ∂μ ≤
            ENNReal.ofReal C₂ * ∫⁻ x' : E,
              ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume := by
        have hstep := hC₂ hδ hGf_slice hr
        refine hstep.trans ?_
        have h_lint : ∫⁻ ζ : E,
              ‖TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ *
                fourierHat (fun z' => G_f (z', r)) ζ‖ₑ ^ 2 ∂μ ≤
            ∫⁻ x' : E,
              ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume := by
          rw [(tanBesselL2_slice_props hGf_slice hδ m htot r hr).2.2.2.2]
          refine lintegral_mono fun ζ => ?_
          dsimp only
          rw [enorm_mul, enorm_mul]
          have hsym_le : ‖TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ‖ₑ ≤
              ‖TangentialBesselOp.tanRegSymbol (t + (s - r_prev)) δ m ζ‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm]
            exact ENNReal.ofReal_le_ofReal (tanRegSymbol_mono_le (by linarith) m hδ.le ζ)
          gcongr
        gcongr
      have hI2 : ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
              ‖fourierHat u₂ η‖ₑ ^ 2 ∂μ ≤
            ENNReal.ofReal C₃ * ∫⁻ x' : E,
              ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume := by
        have hstep := hC₃ hδ hGd_slice hr
        refine hstep.trans ?_
        have h_lint : ∫⁻ ζ : E,
              ‖TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ *
                fourierHat (fun z' => BoundaryCoords.chartTanDeriv i G_f (z', r)) ζ‖ₑ ^ 2 ∂μ ≤
            ∫⁻ x' : E,
              ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume := by
          rw [(tanBesselL2_slice_props hGf_slice hδ m htot r hr).2.2.2.2]
          refine lintegral_mono fun ζ => ?_
          have hcd_r : ContDiff ℝ ∞ (fun z' => G_f (z', r)) := hGf_cd.comp (contDiff_id.prodMk contDiff_const)
          obtain ⟨R, hRb⟩ := (hGf_cs.image continuous_fst).isBounded.subset_closedBall (0 : E)
          have hcs_r : HasCompactSupport (fun z' => G_f (z', r)) :=
            HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 R) fun x' hx' =>
              hRb ⟨(x', r), subset_tsupport G_f hx', rfl⟩
          have hderiv_r : (fun z' => BoundaryCoords.chartTanDeriv i G_f (z', r)) = coordDeriv i (fun z' => G_f (z', r)) :=
            funext fun z' => chartTanDeriv_eq_coordDeriv_of_contDiff i hGf_cd z' r
          dsimp only
          rw [hderiv_r, fourierHat_coordDeriv_of_smooth_compact hcd_r hcs_r i ζ,
            show TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ *
                (Complex.I * ↑(ζ.ofLp i) * fourierHat (fun z' => G_f (z', r)) ζ) =
              (Complex.I * ↑(ζ.ofLp i) * TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ) *
                fourierHat (fun z' => G_f (z', r)) ζ by ring,
            enorm_mul (Complex.I * ↑(ζ.ofLp i) * TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ),
            enorm_mul (TangentialBesselOp.tanRegSymbol (t + (s - r_prev)) δ m ζ)]
          have hnorm_coord : ‖Complex.I * (ζ.ofLp i : ℂ)‖ ≤ (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
            have hi : |ζ.ofLp i| ≤ ‖ζ‖ := by simpa using PiLp.norm_apply_le ζ i
            calc |ζ.ofLp i| ≤ ‖ζ‖ := hi
              _ = Real.sqrt (‖ζ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (1 + ‖ζ‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
              _ = (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
          have hsym : TangentialBesselOp.tanRegSymbol (t + (s - r_prev)) δ m ζ =
              ((1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) : ℝ) *
                TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ := by
            rw [tanRegSymbol_eq_rpow_mul (t + (s - r_prev)) (t + (s - 1 - r_prev)) δ m ζ]
            congr 2; ring
          have hsym_le : ‖Complex.I * ↑(ζ.ofLp i) * TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ‖ₑ ≤
              ‖TangentialBesselOp.tanRegSymbol (t + (s - r_prev)) δ m ζ‖ₑ := by
            rw [← ofReal_norm, ← ofReal_norm]
            refine ENNReal.ofReal_le_ofReal ?_
            calc ‖Complex.I * ↑(ζ.ofLp i) * TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ‖
                = ‖Complex.I * ↑(ζ.ofLp i)‖ * ‖TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ‖ := norm_mul _ _
              _ ≤ (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) * ‖TangentialBesselOp.tanRegSymbol (t + (s - 1 - r_prev)) δ m ζ‖ := by gcongr
              _ = ‖TangentialBesselOp.tanRegSymbol (t + (s - r_prev)) δ m ζ‖ := by
                  rw [hsym, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          gcongr
        gcongr
      have hsq_split : ∀ η : E, ‖fourierHat (fun z' => G_tot (z', r)) η‖ₑ ^ 2 ≤
          4 * ‖fourierHat u₁ η‖ₑ ^ 2 + 4 * ‖fourierHat u₂ η‖ₑ ^ 2 := fun η => by
        rw [hhat_add η]
        have htri : ‖fourierHat u₁ η + fourierHat u₂ η‖ₑ ≤ ‖fourierHat u₁ η‖ₑ + ‖fourierHat u₂ η‖ₑ :=
          enorm_add_le _ _
        have hmul_le : ‖fourierHat u₁ η‖ₑ * ‖fourierHat u₂ η‖ₑ ≤ ‖fourierHat u₁ η‖ₑ ^ 2 + ‖fourierHat u₂ η‖ₑ ^ 2 := by
          rcases le_total ‖fourierHat u₁ η‖ₑ ‖fourierHat u₂ η‖ₑ with h | h
          · calc ‖fourierHat u₁ η‖ₑ * ‖fourierHat u₂ η‖ₑ ≤ ‖fourierHat u₂ η‖ₑ * ‖fourierHat u₂ η‖ₑ := by gcongr
              _ = ‖fourierHat u₂ η‖ₑ ^ 2 := by ring
              _ ≤ ‖fourierHat u₁ η‖ₑ ^ 2 + ‖fourierHat u₂ η‖ₑ ^ 2 := le_add_self
          · calc ‖fourierHat u₁ η‖ₑ * ‖fourierHat u₂ η‖ₑ ≤ ‖fourierHat u₁ η‖ₑ * ‖fourierHat u₁ η‖ₑ := by gcongr
              _ = ‖fourierHat u₁ η‖ₑ ^ 2 := by ring
              _ ≤ ‖fourierHat u₁ η‖ₑ ^ 2 + ‖fourierHat u₂ η‖ₑ ^ 2 := le_self_add
        calc ‖fourierHat u₁ η + fourierHat u₂ η‖ₑ ^ 2
            ≤ (‖fourierHat u₁ η‖ₑ + ‖fourierHat u₂ η‖ₑ) ^ 2 := pow_le_pow_left' htri 2
          _ = ‖fourierHat u₁ η‖ₑ ^ 2 + ‖fourierHat u₂ η‖ₑ ^ 2 + 2 * (‖fourierHat u₁ η‖ₑ * ‖fourierHat u₂ η‖ₑ) := by ring
          _ ≤ ‖fourierHat u₁ η‖ₑ ^ 2 + ‖fourierHat u₂ η‖ₑ ^ 2 + 2 * (‖fourierHat u₁ η‖ₑ ^ 2 + ‖fourierHat u₂ η‖ₑ ^ 2) := by
              gcongr
          _ ≤ 4 * ‖fourierHat u₁ η‖ₑ ^ 2 + 4 * ‖fourierHat u₂ η‖ₑ ^ 2 := by ring_nf; gcongr <;> norm_num
      have hw_meas : Measurable fun η : E => ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 :=
        (ENNReal.measurable_ofReal.comp ((continuous_const.add (continuous_norm.pow 2)).rpow_const
          (fun x => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _))))).measurable).pow_const 2
      have hu1_meas : Measurable fun η : E => ‖fourierHat u₁ η‖ₑ ^ 2 :=
        (continuous_fourierHat hu₁_int).enorm.measurable.pow_const 2
      have hu2_meas : Measurable fun η : E => ‖fourierHat u₂ η‖ₑ ^ 2 :=
        (continuous_fourierHat hu₂_int).enorm.measurable.pow_const 2
      have hm_u1 : Measurable (fun η : E =>
          ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₁ η‖ₑ ^ 2) :=
        hw_meas.mul hu1_meas
      have hm_u2 : Measurable (fun η : E =>
          ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₂ η‖ₑ ^ 2) :=
        hw_meas.mul hu2_meas
      have hm_4u1 : Measurable (fun η : E =>
          4 * (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₁ η‖ₑ ^ 2)) :=
        hm_u1.const_mul 4
      have h_lin : ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
              ‖fourierHat (fun z' => G_tot (z', r)) η‖ₑ ^ 2 ∂μ ≤
            4 * (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₁ η‖ₑ ^ 2 ∂μ) +
            4 * (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₂ η‖ₑ ^ 2 ∂μ) := by
        calc ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
                ‖fourierHat (fun z' => G_tot (z', r)) η‖ₑ ^ 2 ∂μ
            ≤ ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
                (4 * ‖fourierHat u₁ η‖ₑ ^ 2 + 4 * ‖fourierHat u₂ η‖ₑ ^ 2) ∂μ := by
              refine lintegral_mono fun η => ?_
              have hsp := hsq_split η
              gcongr
          _ = ∫⁻ η : E, (4 * (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₁ η‖ₑ ^ 2) +
                4 * (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₂ η‖ₑ ^ 2)) ∂μ := by
              refine lintegral_congr fun η => by ring
          _ = 4 * (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₁ η‖ₑ ^ 2 ∂μ) +
              4 * (∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 * ‖fourierHat u₂ η‖ₑ ^ 2 ∂μ) := by
              rw [lintegral_add_left hm_4u1, lintegral_const_mul _ hm_u1, lintegral_const_mul _ hm_u2]
      have hG_bound : ENNReal.ofReal C₁ * ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
              ‖fourierHat (fun z' => G_tot (z', r)) η‖ₑ ^ 2 ∂μ ≤
            ENNReal.ofReal C_tot * ∫⁻ x' : E,
              ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume := by
        have h_rhs : ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
                ‖fourierHat (fun z' => G_tot (z', r)) η‖ₑ ^ 2 ∂μ ≤
              4 * (ENNReal.ofReal C₂ * ∫⁻ x' : E,
                  ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume) +
                4 * (ENNReal.ofReal C₃ * ∫⁻ x' : E,
                  ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume) :=
          h_lin.trans (add_le_add (by gcongr) (by gcongr))
        calc ENNReal.ofReal C₁ * ∫⁻ η : E, ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ ((s - 1 - r_prev) / 2)) ^ 2 *
                ‖fourierHat (fun z' => G_tot (z', r)) η‖ₑ ^ 2 ∂μ
            ≤ ENNReal.ofReal C₁ * (4 * (ENNReal.ofReal C₂ * ∫⁻ x' : E,
                  ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume) +
                4 * (ENNReal.ofReal C₃ * ∫⁻ x' : E,
                  ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume)) := by
              gcongr
          _ = ENNReal.ofReal C_tot * ∫⁻ x' : E,
                ‖TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f (x', r)‖ₑ ^ 2 ∂volume := by
              have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
              rw [h4, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
                ← ENNReal.ofReal_mul (by positivity), ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← mul_assoc, ← ENNReal.ofReal_mul hC₁0]
      refine (hC₁ hδ hF hG hsm hr).trans ?_
      gcongr)
  refine hhol.trans_eq ?_
  rw [lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m hrp hδ hF_mem).enorm.pow_const 2),
    lintegral_halfSpace_eq_slice ((aesm_tanBesselL2_halfSpace m htot hδ hGf_mem).enorm.pow_const 2),
    lintegral_const_mul'' _ (aemeasurable_slice_normSq_tanBessel m htot hδ hGf_mem)]

end Step4Helpers

section SmoothDbarVartheta

private lemma ckInterClosureW9_nhd_to_univ {n : ℕ} {S : C83.W9.Setting n} {k : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cn n → F}
    (hf : C83.W9.CkInterClosureW9 k S.Ω S.Nhd f) :
    C83.W9.CkInterClosureW9 k S.Ω Set.univ f := by
  have h1 : S.Nhd ∩ S.Ω = Set.univ ∩ S.Ω := by
    rw [Set.univ_inter, Set.inter_eq_right.mpr S.sub_Nhd]
  have h2 : S.Nhd ∩ closure S.Ω = Set.univ ∩ closure S.Ω := by
    rw [Set.univ_inter, Set.inter_eq_right.mpr S.closure_sub_Nhd]
  refine ⟨?_, ?_, fun m hm1 hmk => ?_⟩
  · simpa only [← h1] using hf.1
  · simpa only [← h2] using hf.2.1
  · obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf.2.2 m hm1 hmk
    exact ⟨Dm, by simpa only [← h2] using hDm_cont, fun x hx => hDm_eq x (by rwa [h1])⟩

private lemma ckInterClosureW9_sum {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I O : Set E} (hI : IsOpen I) (hO : IsOpen O)
    (k : ℕ) {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → E → F)
    (hf : ∀ i ∈ s, C83.W9.CkInterClosureW9 k I O (f i)) :
    C83.W9.CkInterClosureW9 k I O (fun z => ∑ i ∈ s, f i z) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨contDiffOn_const, continuousOn_const, fun m hm1 _ =>
      ⟨0, continuousOn_const, fun x _ => by
        rw [show (fun _ : E => (0 : F)) = fun _ => 0 from rfl,
          iteratedFDeriv_const_of_ne (by omega)]⟩⟩
  | insert a s ha ih =>
    have heq : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z :=
      funext fun z => Finset.sum_insert ha
    rw [heq]
    exact ckInterClosureW9_add hI hO (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma smoothOnClosureW9_ofCoeff {n p q : ℕ} (S : C83.W9.Setting n)
    (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ)
    (hc : ∀ I J, C83.W9.SmoothOnClosureW9 S.Ω (c I J)) :
    C83.W9.SmoothOnClosureW9 S.Ω (PQForm.ofCoeff c) := by
  let eBasis : MultiIdx n p → MultiIdx n q → FormFiber n p q := fun I J =>
    FormFiber.ofCoeff fun I' J' => if I' = I ∧ J' = J then (1 : ℂ) else 0
  let basisMul (I : MultiIdx n p) (J : MultiIdx n q) : ℂ →L[ℝ] FormFiber n p q :=
    (ContinuousLinearMap.id ℝ ℂ).smulRight (eBasis I J)
  have heq : (PQForm.ofCoeff c : Cn n → FormFiber n p q) =
      fun z => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, basisMul I J (c I J z) := by
    funext z
    apply FormFiber.ext
    intro I₀ J₀
    simp only [PQForm.ofCoeff]
    have hsum : ∀ {α : Type} (s : Finset α) (g : α → FormFiber n p q),
        (∑ i ∈ s, g i).coeff I₀ J₀ = ∑ i ∈ s, (g i).coeff I₀ J₀ := by
      intro α s g
      classical
      induction s using Finset.induction_on with
      | empty => simp [FormFiber.coeff]
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, FormFiber.coeff_add, ih]
    rw [hsum]
    simp_rw [hsum]
    have hterm : ∀ I J, (basisMul I J (c I J z)).coeff I₀ J₀ =
        if I = I₀ then (if J = J₀ then c I J z else 0) else 0 := fun I J => by
      change (c I J z • eBasis I J).coeff I₀ J₀ = _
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
  rw [heq]
  intro k
  refine ckInterClosureW9_sum S.isOpen_Ω isOpen_univ k Finset.univ _ fun I _ => ?_
  refine ckInterClosureW9_sum S.isOpen_Ω isOpen_univ k Finset.univ _ fun J _ => ?_
  exact ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k (basisMul I J) ((hc I J) k)

private lemma ckInterClosureW9_congr_closure {n : ℕ} {S : C83.W9.Setting n} {k : ℕ}
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Cn n → F}
    (hg : C83.W9.CkInterClosureW9 k S.Ω Set.univ g)
    (heq : ∀ z ∈ closure S.Ω, f z = g z) :
    C83.W9.CkInterClosureW9 k S.Ω Set.univ f := by
  have heq_O : Set.EqOn f g (Set.univ ∩ S.Ω) := fun z hz => heq z (subset_closure hz.2)
  have heq_cl : Set.EqOn f g (Set.univ ∩ closure S.Ω) := fun z hz => heq z hz.2
  have h1 : ContDiffOn ℝ k f (Set.univ ∩ S.Ω) := hg.1.congr heq_O
  have h2 : ContinuousOn f (Set.univ ∩ closure S.Ω) := hg.2.1.congr heq_cl
  refine ⟨h1, h2, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨Dm, hDm_cont, fun x hx => ?_⟩
  have hev : f =ᶠ[𝓝 x] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨S.Ω, S.isOpen_Ω.mem_nhds hx.2, fun y hy => heq y (subset_closure hy)⟩
  rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds, hDm_eq x hx]

private lemma smoothOnClosureW9_fderivLim {n : ℕ} (S : C83.W9.Setting n)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cn n → F}
    (hf : C83.W9.SmoothOnClosureW9 S.Ω f) :
    C83.W9.SmoothOnClosureW9 S.Ω (C83.W9.fderivLim S.Ω f) := fun k => by
  obtain ⟨u₁, hu₁_ck, hu₁_eq⟩ := ckInterClosureW9_fderiv S.isOpen_Ω isOpen_univ (hf (k + 1))
  refine ckInterClosureW9_congr_closure hu₁_ck fun z hzcl => ?_
  have ht : Filter.Tendsto (fderiv ℝ f) (𝓝[S.Ω] z) (𝓝 (u₁ z)) := by
    have hcont : ContinuousWithinAt u₁ S.Ω z :=
      (hu₁_ck.2.1 z ⟨Set.mem_univ z, hzcl⟩).mono fun x hx => ⟨Set.mem_univ x, subset_closure hx⟩
    have hev : Filter.EventuallyEq (𝓝[S.Ω] z) (fderiv ℝ f) u₁ :=
      eventually_nhdsWithin_of_forall fun x hx => (hu₁_eq x ⟨Set.mem_univ x, hx⟩).symm
    exact hcont.tendsto.congr' hev.symm
  exact C83.W9.fderivLim_eq_of_tendsto hzcl ht

private lemma smoothOnClosureW9_dzLim {n : ℕ} (S : C83.W9.Setting n) (j : Fin n)
    {f : Cn n → ℂ} (hf : C83.W9.SmoothOnClosureW9 S.Ω f) :
    C83.W9.SmoothOnClosureW9 S.Ω (C83.W9.dzLim S.Ω j f) := by
  let ev1 : (Cn n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Cn.e j)
  let ev2 : (Cn n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e j)
  let mulHalf : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (1 / 2 : ℂ)
  let mulNegI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (-Complex.I)
  have heq : C83.W9.dzLim S.Ω j f = fun z =>
      mulHalf (ev1 (C83.W9.fderivLim S.Ω f z) + mulNegI (ev2 (C83.W9.fderivLim S.Ω f z))) := by
    ext z
    simp [C83.W9.dzLim, mulHalf, mulNegI, ev1, ev2, sub_eq_add_neg]
  rw [heq]
  intro k
  have hfl := smoothOnClosureW9_fderivLim S hf k
  exact ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k mulHalf
    (ckInterClosureW9_add S.isOpen_Ω isOpen_univ
      (ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k ev1 hfl)
      (ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k mulNegI
        (ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k ev2 hfl)))

private lemma smoothOnClosureW9_dzbarLim {n : ℕ} (S : C83.W9.Setting n) (j : Fin n)
    {f : Cn n → ℂ} (hf : C83.W9.SmoothOnClosureW9 S.Ω f) :
    C83.W9.SmoothOnClosureW9 S.Ω (C83.W9.dzbarLim S.Ω j f) := by
  let ev1 : (Cn n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Cn.e j)
  let ev2 : (Cn n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e j)
  let mulHalf : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (1 / 2 : ℂ)
  let mulPosI : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ Complex.I
  have heq : C83.W9.dzbarLim S.Ω j f = fun z =>
      mulHalf (ev1 (C83.W9.fderivLim S.Ω f z) + mulPosI (ev2 (C83.W9.fderivLim S.Ω f z))) := by
    ext z
    simp [C83.W9.dzbarLim, mulHalf, mulPosI, ev1, ev2]
  rw [heq]
  intro k
  have hfl := smoothOnClosureW9_fderivLim S hf k
  exact ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k mulHalf
    (ckInterClosureW9_add S.isOpen_Ω isOpen_univ
      (ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k ev1 hfl)
      (ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k mulPosI
        (ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k ev2 hfl)))

private lemma smoothOnClosureW9_exteriorMap {n p q : ℕ} (S : C83.W9.Setting n)
    (A B : Cn n → Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => A z j k) S.Nhd)
    (hB : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => B z j k) S.Nhd)
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u) :
    C83.W9.SmoothOnClosureW9 S.Ω (fun z => C87.exteriorMap (A z) (B z) (u z)) := by
  have hprod_cd : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → Cn n → ℂ),
      (∀ a ∈ s, ContDiffOn ℝ ∞ (f a) S.Nhd) →
      ContDiffOn ℝ ∞ (fun z => ∏ a ∈ s, f a z) S.Nhd := by
    intro ι _ s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _
      simpa using (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Cn n => (1 : ℂ)) S.Nhd)
    | insert a s ha ih =>
      intro f hf
      have heq : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z :=
        funext fun z => Finset.prod_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih f fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hdetA : ∀ (I I' : MultiIdx n p),
      ContDiffOn ℝ ∞ (fun z => ((A z).submatrix I'.toTuple I.toTuple).det) S.Nhd := by
    intro I I'
    have hdet_eq : (fun z => ((A z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin p, A z (I'.toTuple (σ a)) (I.toTuple a) := by
      ext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hdet_eq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (hprod_cd Finset.univ _ fun a _ => ?_)
    exact hA (I'.toTuple (σ a)) (I.toTuple a)
  have hdetB : ∀ (J J' : MultiIdx n q),
      ContDiffOn ℝ ∞ (fun z => ((B z).submatrix J'.toTuple J.toTuple).det) S.Nhd := by
    intro J J'
    have hdet_eq : (fun z => ((B z).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ a : Fin q, B z (J'.toTuple (σ a)) (J.toTuple a) := by
      ext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hdet_eq]
    refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (hprod_cd Finset.univ _ fun a _ => ?_)
    exact hB (J'.toTuple (σ a)) (J.toTuple a)
  let coordFiber (I' : MultiIdx n p) (J' : MultiIdx n q) : FormFiber n p q →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f.coeff I' J'
        map_add' := fun f g => by simp
        map_smul' := fun r f => by simp }
      1 (fun f => by change ‖f.coeff I' J'‖ ≤ 1 * ‖f‖; rw [one_mul]; exact PiLp.norm_apply_le f (I', J'))
  have heq : (fun z => C87.exteriorMap (A z) (B z) (u z)) =
      PQForm.ofCoeff (fun I J z =>
        ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          (((A z).submatrix I'.toTuple I.toTuple).det * ((B z).submatrix J'.toTuple J.toTuple).det) *
            coordFiber I' J' (u z)) := by
    ext1 z
    apply FormFiber.ext
    intro I J
    simp only [C87.exteriorMap, FormFiber.coeff_ofCoeff, PQForm.ofCoeff]
    refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
    have hcf : coordFiber I' J' (u z) = (u z).coeff I' J' := rfl
    rw [hcf]; ring
  rw [heq]
  refine smoothOnClosureW9_ofCoeff S _ fun I J k => ?_
  refine ckInterClosureW9_nhd_to_univ ?_
  refine ckInterClosureW9_sum S.isOpen_Ω S.isOpen_Nhd k Finset.univ _ fun I' _ => ?_
  refine ckInterClosureW9_sum S.isOpen_Ω S.isOpen_Nhd k Finset.univ _ fun J' _ => ?_
  exact ckInterClosureW9_bilinear S.isOpen_Ω S.isOpen_Nhd k (ContinuousLinearMap.mul ℝ ℂ)
    ((hdetA I I').mul (hdetB J J'))
    (ckInterClosureW9_comp_clm S.isOpen_Ω S.isOpen_Nhd k (coordFiber I' J')
      ((hu k).mono_open (Set.subset_univ _)))

private lemma smoothOnClosureW9_dbar {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u) :
    C83.W9.SmoothOnClosureW9 S.Ω (S.dbar u) := by
  let coordFiber (I' : MultiIdx n p) (J' : MultiIdx n q) : FormFiber n p q →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f.coeff I' J'
        map_add' := fun f g => by simp
        map_smul' := fun r f => by simp }
      1 (fun f => by change ‖f.coeff I' J'‖ ≤ 1 * ‖f‖; rw [one_mul]; exact PiLp.norm_apply_le f (I', J'))
  refine smoothOnClosureW9_ofCoeff S _ fun I J k => ?_
  have hmul : ∀ c : ℂ, C83.W9.SmoothOnClosureW9 S.Ω
      (fun z => c * ∑ b ∈ J.1.attach, wedgeSign J.1 b.1 *
        C83.W9.dzbarLim S.Ω b.1 (fun w => coordFiber I (J.erase b.1 b.2) (u w)) z) := fun c => by
    intro k'
    refine ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k' (ContinuousLinearMap.mul ℝ ℂ c) ?_
    refine ckInterClosureW9_sum S.isOpen_Ω isOpen_univ k' J.1.attach _ fun b _ => ?_
    refine ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ k'
      (ContinuousLinearMap.mul ℝ ℂ (wedgeSign J.1 b.1)) ?_
    exact smoothOnClosureW9_dzbarLim S b.1
      (fun m => ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ m (coordFiber I (J.erase b.1 b.2)) (hu m)) k'
  exact hmul (koszulSign p) k

private lemma smoothOnClosureW9_vartheta {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u) :
    C83.W9.SmoothOnClosureW9 S.Ω (S.vartheta u) := by
  let sharpU : PQForm n p q := fun z => C83.W9.metricSharp (S.G z) (u z)
  have hsharp : C83.W9.SmoothOnClosureW9 S.Ω sharpU :=
    smoothOnClosureW9_exteriorMap S (fun z => (S.G z)⁻¹.transpose) (fun z => (S.G z)⁻¹)
      (fun j k => S.contDiffOn_inv_G k j) (fun j k => S.contDiffOn_inv_G j k) hu
  let coordFiber (I' : MultiIdx n p) (J' : MultiIdx n q) : FormFiber n p q →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f.coeff I' J'
        map_add' := fun f g => by simp
        map_smul' := fun r f => by simp }
      1 (fun f => by change ‖f.coeff I' J'‖ ≤ 1 * ‖f‖; rw [one_mul]; exact PiLp.norm_apply_le f (I', J'))
  have hκ : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) S.Nhd :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa
  have hκ_inv : ContDiffOn ℝ ∞ (fun z => ((S.kappa z : ℂ)⁻¹)) S.Nhd :=
    hκ.inv fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos hz).ne'
  let tildeH : PQForm n p q := fun z => (S.kappa z : ℂ) • sharpU z
  have htildeH : C83.W9.SmoothOnClosureW9 S.Ω tildeH := by
    have heq : tildeH = PQForm.ofCoeff (fun I J z => (S.kappa z : ℂ) * coordFiber I J (sharpU z)) := by
      ext1 z; apply FormFiber.ext; intro I J; rfl
    rw [heq]
    refine smoothOnClosureW9_ofCoeff S _ fun I J k => ckInterClosureW9_nhd_to_univ ?_
    exact ckInterClosureW9_bilinear S.isOpen_Ω S.isOpen_Nhd k (ContinuousLinearMap.mul ℝ ℂ) hκ
      (ckInterClosureW9_comp_clm S.isOpen_Ω S.isOpen_Nhd k (coordFiber I J)
        ((hsharp k).mono_open (Set.subset_univ _)))
  have hpre : ∀ (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1)),
      C83.W9.SmoothOnClosureW9 S.Ω (PQForm.prependBar tildeH I k K) := fun I k K m => by
    cases q with
    | zero =>
      have h0 : PQForm.prependBar tildeH I k K = fun _ => (0 : ℂ) := by
        ext z
        simp [PQForm.prependBar, FormFiber.prependBar, prependCoeff_zero]
      rw [h0]
      exact ⟨contDiffOn_const, continuousOn_const, fun m' hm1 _ =>
        ⟨0, continuousOn_const, fun x _ => by
          rw [show (fun _ : Cn n => (0 : ℂ)) = fun _ => 0 from rfl,
            iteratedFDeriv_const_of_ne (by omega)]⟩⟩
    | succ r =>
      by_cases hk : k ∈ K.1
      · have h0 : PQForm.prependBar tildeH I k K = fun _ => (0 : ℂ) := by
          ext z
          dsimp only [PQForm.prependBar, FormFiber.prependBar]
          rw [prependCoeff_succ]
          simp only [formCoeffExt_of_mem _ hk]
        rw [h0]
        exact ⟨contDiffOn_const, continuousOn_const, fun m' hm1 _ =>
          ⟨0, continuousOn_const, fun x _ => by
            rw [show (fun _ : Cn n => (0 : ℂ)) = fun _ => 0 from rfl,
              iteratedFDeriv_const_of_ne (by omega)]⟩⟩
      · have heq : PQForm.prependBar tildeH I k K = fun z =>
            ContinuousLinearMap.mul ℝ ℂ (wedgeSign K.1 k)
              (coordFiber I (MultiIdx.insert k K hk) (tildeH z)) := by
          ext z
          dsimp only [PQForm.prependBar, FormFiber.prependBar]
          rw [prependCoeff_succ]
          simp only [formCoeffExt_of_notMem _ hk]
          rfl
        rw [heq]
        exact ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ m _
          (ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ m (coordFiber I (MultiIdx.insert k K hk)) (htildeH m))
  let innerForm : PQForm n p (q - 1) := PQForm.ofCoeff fun I K z =>
    -koszulSign p * ∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar tildeH I k K) z
  have hinner : C83.W9.SmoothOnClosureW9 S.Ω innerForm := by
    refine smoothOnClosureW9_ofCoeff S _ fun I K m => ?_
    refine ckInterClosureW9_comp_clm S.isOpen_Ω isOpen_univ m (ContinuousLinearMap.mul ℝ ℂ (-koszulSign p)) ?_
    exact ckInterClosureW9_sum S.isOpen_Ω isOpen_univ m Finset.univ _ fun k _ =>
      smoothOnClosureW9_dzLim S k (hpre I k K) m
  let flatForm : PQForm n p (q - 1) := fun z => C83.W9.metricFlat (S.G z) (innerForm z)
  have hflat : C83.W9.SmoothOnClosureW9 S.Ω flatForm :=
    smoothOnClosureW9_exteriorMap S (fun z => (S.G z).transpose) (fun z => S.G z)
      (fun j k => S.smooth_G k j) (fun j k => S.smooth_G j k) hinner
  let coordOut (I' : MultiIdx n p) (J' : MultiIdx n (q - 1)) : FormFiber n p (q - 1) →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => f.coeff I' J'
        map_add' := fun f g => by simp
        map_smul' := fun r f => by simp }
      1 (fun f => by change ‖f.coeff I' J'‖ ≤ 1 * ‖f‖; rw [one_mul]; exact PiLp.norm_apply_le f (I', J'))
  have heq_v : S.vartheta u = PQForm.ofCoeff (fun I K z =>
      ((S.kappa z : ℂ)⁻¹) * coordOut I K (flatForm z)) := by
    ext1 z; apply FormFiber.ext; intro I K; rfl
  rw [heq_v]
  refine smoothOnClosureW9_ofCoeff S _ fun I K m => ckInterClosureW9_nhd_to_univ ?_
  exact ckInterClosureW9_bilinear S.isOpen_Ω S.isOpen_Nhd m (ContinuousLinearMap.mul ℝ ℂ) hκ_inv
    (ckInterClosureW9_comp_clm S.isOpen_Ω S.isOpen_Nhd m (coordOut I K)
      ((hflat m).mono_open (Set.subset_univ _)))

private lemma dbar_vartheta_eqOn_open_support {n p q : ℕ} (S : C83.W9.Setting n)
    {u₁ u₂ : PQForm n p q} {z : Cn n} (hz : z ∈ S.Ω) (hev : u₁ =ᶠ[𝓝 z] u₂) :
    S.dbar u₁ z = S.dbar u₂ z ∧ S.vartheta u₁ z = S.vartheta u₂ z := by
  have hfd_coeff : ∀ I J, C83.W9.fderivLim S.Ω (PQForm.coeff u₁ I J) z =
      C83.W9.fderivLim S.Ω (PQForm.coeff u₂ I J) z := fun I J => by
    rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz,
      C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz]
    have hc : PQForm.coeff u₁ I J =ᶠ[𝓝 z] PQForm.coeff u₂ I J :=
      hev.mono fun w hw => congrArg (fun f => FormFiber.coeff f I J) hw
    exact hc.fderiv_eq
  have hdbar : S.dbar u₁ z = S.dbar u₂ z := by
    apply FormFiber.ext
    intro I J
    change PQForm.coeff (S.dbar u₁) I J z = PQForm.coeff (S.dbar u₂) I J z
    simp only [C83.W9.Setting.dbar, PQForm.coeff, PQForm.ofCoeff]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    simp only [C83.W9.dzbarLim, hfd_coeff]
  have hvart : S.vartheta u₁ z = S.vartheta u₂ z := by
    dsimp only [C83.W9.Setting.vartheta]
    refine congrArg (fun f => ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) f) ?_
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff]
    refine congrArg (-koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
    have hpre : PQForm.prependBar (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u₁ w)) I k K =ᶠ[𝓝 z]
        PQForm.prependBar (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u₂ w)) I k K :=
      hev.mono fun w hw => congrArg (fun f =>
        FormFiber.prependBar ((S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) f) I k K) hw
    have hfl :
        C83.W9.fderivLim S.Ω
          (PQForm.prependBar (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u₁ w)) I k K) z =
        C83.W9.fderivLim S.Ω
          (PQForm.prependBar (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u₂ w)) I k K) z := by
      rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz,
        C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz]
      exact hpre.fderiv_eq
    simp only [C83.W9.dzLim, hfl]
  exact ⟨hdbar, hvart⟩

private lemma vanishesNormalIntrinsic_smul_real {n p q : ℕ} {S : C83.W9.Setting n}
    {z : Cn n} {f : FormFiber n p q} (c : ℝ)
    (hf : BoundaryCoords.VanishesNormalIntrinsic S z f) :
    BoundaryCoords.VanishesNormalIntrinsic S z ((c : ℂ) • f) := by
  intro ρ Vρ hzV hρ om hom hnorm I J hmemJ
  have h0 := hf ρ Vρ hzV hρ om hom hnorm I J hmemJ
  rw [C83.W9.coframeCoeff, C87.frameCoeff_smul, FormFiber.coeff_smul, ← C83.W9.coframeCoeff, h0, mul_zero]

end SmoothDbarVartheta

section FirstOrderOpCommutator

private noncomputable def normSqH {n : ℕ} (f : C87.ChartSpace n → ℂ) : ℝ :=
  (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 ∂volume).toReal

private lemma normSqH_nonneg {n : ℕ} (f : C87.ChartSpace n → ℂ) : 0 ≤ normSqH f :=
  ENNReal.toReal_nonneg

private lemma normSqH_congr_halfSpace {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (h : ∀ y : C87.ChartSpace n, y.2 < 0 → f y = g y) :
    normSqH f = normSqH g := by
  unfold normSqH
  rw [setLIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => by rw [h y hy]]

private lemma lintegral_normSq_lt_top_of_memLp {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 ∂volume < ⊤ := by
  have h2 := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top
  simpa using h2

private lemma normSqH_sum_le {n : ℕ} {ι : Type*} [Fintype ι] (f : ι → C87.ChartSpace n → ℂ)
    (hf : ∀ i : ι, MemLp (f i) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    normSqH (fun y => ∑ i : ι, f i y) ≤ (Fintype.card ι : ℝ) * ∑ i : ι, normSqH (f i) := by
  have hpt : ∀ y, ‖∑ i : ι, f i y‖ₑ ^ 2 ≤
      ((Fintype.card ι : ℕ) : ℝ≥0∞) * ∑ i : ι, ‖f i y‖ₑ ^ 2 := fun y => by
    have hreal : ‖∑ i : ι, f i y‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, ‖f i y‖ ^ 2 := by
      calc ‖∑ i : ι, f i y‖ ^ 2 ≤ (∑ i : ι, ‖f i y‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ = (∑ i ∈ (Finset.univ : Finset ι), ‖f i y‖) ^ 2 := rfl
        _ ≤ ((Finset.univ : Finset ι).card : ℝ) * ∑ i ∈ (Finset.univ : Finset ι), ‖f i y‖ ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = (Fintype.card ι : ℝ) * ∑ i : ι, ‖f i y‖ ^ 2 := by simp
    have h1 : ‖∑ i : ι, f i y‖ₑ ^ 2 = ENNReal.ofReal (‖∑ i : ι, f i y‖ ^ 2) := by
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    have h2 : ((Fintype.card ι : ℕ) : ℝ≥0∞) * ∑ i : ι, ‖f i y‖ₑ ^ 2 =
        ENNReal.ofReal ((Fintype.card ι : ℝ) * ∑ i : ι, ‖f i y‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg fun i _ => sq_nonneg _]
      congr 2; ext i; rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [h1, h2]
    exact ENNReal.ofReal_le_ofReal hreal
  have hlin : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖∑ i : ι, f i y‖ₑ ^ 2 ∂volume ≤
      ((Fintype.card ι : ℕ) : ℝ≥0∞) * ∑ i : ι, ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f i y‖ₑ ^ 2 ∂volume := by
    refine (lintegral_mono hpt).trans_eq ?_
    have hae : ∀ i ∈ (Finset.univ : Finset ι),
        AEMeasurable (fun y => ‖f i y‖ₑ ^ 2) (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      fun i _ => (hf i).aestronglyMeasurable.enorm.pow_const 2
    rw [lintegral_const_mul'' _ (Finset.aemeasurable_fun_sum Finset.univ hae),
      lintegral_finsetSum' Finset.univ hae]
  have hfin : ∀ i : ι, ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f i y‖ₑ ^ 2 ∂volume ≠ ⊤ := fun i =>
    (lintegral_normSq_lt_top_of_memLp (hf i)).ne
  have hne : ((Fintype.card ι : ℕ) : ℝ≥0∞) *
      ∑ i : ι, ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f i y‖ₑ ^ 2 ∂volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.sum_ne_top.mpr fun i _ => hfin i)
  have hr := ENNReal.toReal_mono hne hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_sum fun i _ => hfin i] at hr
  simpa [normSqH] using hr

private lemma normSqH_add_le {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hg : MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    normSqH (fun y => f y + g y) ≤ 2 * normSqH f + 2 * normSqH g := by
  let pair : Fin 2 → C87.ChartSpace n → ℂ := fun j => if j = 0 then f else g
  have hpair : ∀ j : Fin 2, MemLp (pair j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun j => by
    fin_cases j <;> simpa [pair]
  have hsum := normSqH_sum_le pair hpair
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fintype.card_fin, Nat.cast_ofNat, pair] at hsum
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, ↓reduceIte] at hsum
  linarith

private lemma normSqH_sub_le {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hg : MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    normSqH (fun y => f y - g y) ≤ 2 * normSqH f + 2 * normSqH g := by
  have heq : (fun y => f y - g y) = fun y => f y + (-g y) := by ext y; ring
  have hng : normSqH (fun y => -g y) = normSqH g := by simp [normSqH]
  rw [heq, ← hng]
  exact normSqH_add_le hf hg.neg

private lemma normSqH_bdd_mul_le {n : ℕ} {ψ f : C87.ChartSpace n → ℂ} {B : ℝ} (_hB0 : 0 ≤ B)
    (hψ_le : ∀ y : C87.ChartSpace n, ‖ψ y‖ ≤ B)
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    normSqH (fun y => ψ y * f y) ≤ B ^ 2 * normSqH f := by
  have hpt : ∀ y, ‖ψ y * f y‖ₑ ^ 2 ≤ ENNReal.ofReal (B ^ 2) * ‖f y‖ₑ ^ 2 := fun y => by
    rw [enorm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hψ_le y) 2)
  have hlin : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖ψ y * f y‖ₑ ^ 2 ∂volume ≤
      ENNReal.ofReal (B ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 ∂volume := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hf_top : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 ∂volume ≠ ⊤ :=
    (lintegral_normSq_lt_top_of_memLp hf).ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_top) hlin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg B)] at hr
  simpa [normSqH] using hr

private lemma normSqH_const_mul_le {n : ℕ} (c : ℂ) (f : C87.ChartSpace n → ℂ)
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    normSqH (fun y => c * f y) ≤ ‖c‖ ^ 2 * normSqH f :=
  normSqH_bdd_mul_le (norm_nonneg c) (fun _ => le_rfl) hf

private lemma toReal_lintegral_sum_eq_sum_normSqH {n : ℕ} {ι : Type*} [Fintype ι]
    (f : ι → C87.ChartSpace n → ℂ)
    (hf : ∀ i : ι, MemLp (f i) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ i : ι, ‖f i y‖ₑ ^ 2 ∂volume).toReal =
      ∑ i : ι, normSqH (f i) := by
  have hae : ∀ i ∈ (Finset.univ : Finset ι),
      AEMeasurable (fun y => ‖f i y‖ₑ ^ 2) (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun i _ => (hf i).aestronglyMeasurable.enorm.pow_const 2
  rw [lintegral_finsetSum' Finset.univ hae, ENNReal.toReal_sum fun i _ =>
    (lintegral_normSq_lt_top_of_memLp (hf i)).ne]
  rfl

private lemma toReal_tanBesselL2_halfSpace_mono_le {n : ℕ} {s t δ : ℝ} (hst : s ≤ t)
    (m : ℕ) (ht : t ≤ (2 * m : ℝ)) (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : SliceCCInfOnHalfSpace f) (hf_mem : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    normSqH (TangentialBesselOp.tanBesselL2 s δ m f) ≤
      normSqH (TangentialBesselOp.tanBesselL2 t δ m f) := by
  have hlt : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ∂volume < ⊤ :=
    lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace t m ht hδ hf_mem).1
  exact ENNReal.toReal_mono hlt.ne (tanBesselL2_halfSpace_mono_le hst m ht hδ hf hf_mem)

private lemma toReal_tanBesselL2_halfSpace_mul_le {n : ℕ} {ψ : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        normSqH (TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * f z)) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 t δ m f) := by
  obtain ⟨C, hC0, hC⟩ := tanBesselL2_halfSpace_mul_le hψ_cd hψ_cs t m hm
  refine ⟨C, hC0, fun {δ} hδ {f} hf hf_mem => ?_⟩
  have hlt : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 ∂volume < ⊤ :=
    lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace t m hm hδ hf_mem).1
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne) (hC hδ hf hf_mem)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hr
  exact hr

private lemma toReal_tanBesselL2_halfSpace_comm_le {n : ℕ} {a : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        normSqH (fun y => a y * TangentialBesselOp.tanBesselL2 t δ m f y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * f z) y) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 (t - 1) δ m f) := by
  obtain ⟨C, hC0, hC⟩ := tanBesselL2_halfSpace_comm_le ha_cd ha_cs t m hm
  refine ⟨C, hC0, fun {δ} hδ {f} hf hf_mem => ?_⟩
  have hlt : ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m f y‖ₑ ^ 2 ∂volume < ⊤ :=
    lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace (t - 1) m (by linarith) hδ hf_mem).1
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne) (hC hδ hf hf_mem)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hr
  exact hr

private lemma toReal_tanBesselL2_halfSpace_chartTanDeriv_le {n : ℕ} {ψ : C87.ChartSpace n → ℂ}
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (i : Fin (2 * n - 1)) (t : ℝ) (m : ℕ) (hm1 : t + 1 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {G : C87.ChartSpace n → ℂ},
      ContDiff ℝ ∞ G → HasCompactSupport G →
        normSqH (TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * BoundaryCoords.chartTanDeriv i G z)) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 (t + 1) δ m G) := by
  obtain ⟨C, hC0, hC⟩ := tanBesselL2_halfSpace_chartTanDeriv_le hψ_cd hψ_cs i t m hm1
  refine ⟨C, hC0, fun {δ} hδ {G} hG_cd hG_cs => ?_⟩
  have hG_mem : MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hG_cd.continuous.memLp_of_hasCompactSupport hG_cs : MemLp _ 2 volume).restrict _
  have hlt : ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖TangentialBesselOp.tanBesselL2 (t + 1) δ m G y‖ₑ ^ 2 ∂volume < ⊤ :=
    lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace (t + 1) m hm1 hδ hG_mem).1
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hlt.ne) (hC hδ hG_cd hG_cs)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC0] at hr
  exact hr

private lemma abs_re_setIntegral_le_of_enorm {n : ℕ} {A : C87.ChartSpace n → ℂ}
    {B₁ B₂ : ℝ≥0∞} {C τ : ℝ} (hC0 : 0 ≤ C) (hτ : 0 < τ)
    (hB₁ : B₁ < ⊤) (hB₂ : B₂ < ⊤)
    (hle : ‖∫ y in C83.W9.HalfSpaceOpen n, A y ∂volume‖ₑ ≤
      B₁ ^ (1 / 2 : ℝ) * (ENNReal.ofReal C * B₂) ^ (1 / 2 : ℝ)) :
    |(∫ y in C83.W9.HalfSpaceOpen n, A y ∂volume).re| ≤
      τ * B₁.toReal + (4 * τ)⁻¹ * C * B₂.toReal := by
  have hne1 : B₁ ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hB₁.ne
  have hne2 : (ENNReal.ofReal C * B₂) ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₂.ne)
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top hne1 hne2) hle
  rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hC0] at hr
  have hre : |(∫ y in C83.W9.HalfSpaceOpen n, A y ∂volume).re| ≤
      ‖∫ y in C83.W9.HalfSpaceOpen n, A y ∂volume‖ := Complex.abs_re_le_norm _
  have ham : (B₁.toReal) ^ (1 / 2 : ℝ) * (C * B₂.toReal) ^ (1 / 2 : ℝ) ≤
      τ * B₁.toReal + (4 * τ)⁻¹ * (C * B₂.toReal) := by
    let x : ℝ := Real.sqrt τ * (B₁.toReal) ^ (1 / 2 : ℝ)
    let y : ℝ := (2 * Real.sqrt τ)⁻¹ * (C * B₂.toReal) ^ (1 / 2 : ℝ)
    have hsq : 0 ≤ (x - y) ^ 2 := sq_nonneg _
    have hx2 : x ^ 2 = τ * B₁.toReal := by
      rw [mul_pow, Real.sq_sqrt hτ.le, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
      norm_num
    have hy2 : y ^ 2 = (4 * τ)⁻¹ * (C * B₂.toReal) := by
      rw [mul_pow, inv_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt hτ.le,
        ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hC0 ENNReal.toReal_nonneg)]
      norm_num
    have hxy : 2 * x * y = (B₁.toReal) ^ (1 / 2 : ℝ) * (C * B₂.toReal) ^ (1 / 2 : ℝ) := by
      have hsqt : Real.sqrt τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      dsimp only [x, y]
      field_simp [hsqt]
    linarith [hsq]
  linarith

private lemma abs_re_integral_mul_conj_le_tau {n : ℕ} {F G : C87.ChartSpace n → ℂ}
    (hF : MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hG : MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    {τ : ℝ} (hτ : 0 < τ) :
    |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (G y) ∂volume).re| ≤
      τ * normSqH F + (4 * τ)⁻¹ * normSqH G := by
  have hle_e : ‖∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (G y) ∂volume‖ₑ ≤
      (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖F y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) *
        (1 * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖G y‖ₑ ^ 2 ∂volume) ^ (1 / 2 : ℝ) := by
    have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (C83.W9.HalfSpaceOpen n))
      (fun y => F y * starRingEnd ℂ (G y))
    have h2 : ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖F y * starRingEnd ℂ (G y)‖ₑ ∂volume =
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖F y‖ₑ * ‖G y‖ₑ ∂volume := by
      refine lintegral_congr fun y => by simp [enorm_mul]
    have hhol := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (C83.W9.HalfSpaceOpen n))
      (p := (2 : ℝ)) (q := (2 : ℝ)) Real.HolderConjugate.two_two
      hF.aestronglyMeasurable.enorm hG.aestronglyMeasurable.enorm
    have hr := h1.trans (h2.le.trans hhol)
    simpa only [one_mul, show (2 : ℝ) = ((2 : ℕ) : ℝ) from rfl, ENNReal.rpow_natCast] using hr
  have hres := abs_re_setIntegral_le_of_enorm (C := 1) zero_le_one hτ
    (lintegral_normSq_lt_top_of_memLp hF) (lintegral_normSq_lt_top_of_memLp hG)
    (by simpa only [ENNReal.ofReal_one] using hle_e)
  simpa only [mul_one, normSqH] using hres

private lemma toReal_inner_halfSpace_ratio_mul_tanBessel {n : ℕ} (r_prev s t : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (htm : t ≤ (2 * m : ℝ))
    (htot : t + (s - r_prev) ≤ (2 * m : ℝ))
    (ψ ϕ : C87.ChartSpace n → ℂ)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ {F G f : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        (∀ y : C87.ChartSpace n, y.2 < 0 → G y = ϕ y * TangentialBesselOp.tanBesselL2 t δ m f y) →
          |(∫ y in C83.W9.HalfSpaceOpen n,
              F y * starRingEnd ℂ (ψ y * TangentialBesselOp.tanBesselL2 s δ m G y) ∂volume).re| ≤
            τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
              (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m f) := by
  obtain ⟨C, hC0, hC⟩ := inner_halfSpace_ratio_mul_tanBessel r_prev s t m hrp hsm htm htot ψ ϕ hψ_cd hψ_cs hϕ_cd hϕ_cs
  refine ⟨C, hC0, fun {δ} hδ {τ} hτ {F} {G} {f} hF hF_mem hG hG_mem hf hf_mem hG_eq => ?_⟩
  exact abs_re_setIntegral_le_of_enorm hC0 hτ
    (lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace r_prev m hrp hδ hF_mem).1)
    (lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace (t + (s - r_prev)) m htot hδ hf_mem).1)
    (hC hδ hF hF_mem hG hG_mem hf hf_mem hG_eq)

private lemma toReal_inner_halfSpace_ratio_comm_direct {n : ℕ} (r_prev s : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (hs_le : s - 1 ≤ r_prev)
    (a : C87.ChartSpace n → ℂ) (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ {F G : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G y -
              TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G w) y) ∂volume).re| ≤
            (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) + τ * normSqH G := by
  obtain ⟨C, hC0, hC⟩ := inner_halfSpace_ratio_comm_direct r_prev s m hrp hsm hs_le a ha_cd ha_cs
  let C' : ℝ := max C 1
  refine ⟨C', by positivity, fun {δ} hδ {τ} hτ {F} {G} hF hF_mem hG hG_mem => ?_⟩
  have hC'_pos : 0 < C' := lt_max_of_lt_right zero_lt_one
  have hτ'_pos : 0 < (4 * (τ / C'))⁻¹ := inv_pos.mpr (by positivity)
  have h1 := abs_re_setIntegral_le_of_enorm hC0 hτ'_pos
    (lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace r_prev m hrp hδ hF_mem).1)
    (lintegral_normSq_lt_top_of_memLp hG_mem)
    (hC hδ hF hF_mem hG hG_mem)
  have hinv_eq : (4 * (τ / C'))⁻¹ = (4 * τ)⁻¹ * C' := by
    field_simp
  have hinv2_eq : (4 * (4 * (τ / C'))⁻¹)⁻¹ = τ / C' := by
    field_simp
  have hG_le : (τ / C') * C * normSqH G ≤ τ * normSqH G := by
    have hC_le : C ≤ C' := le_max_left _ _
    have hcoeff : (τ / C') * C ≤ τ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hC'_pos]
      exact mul_le_mul_of_nonneg_left hC_le hτ.le
    exact mul_le_mul_of_nonneg_right hcoeff ENNReal.toReal_nonneg
  rw [hinv2_eq, hinv_eq] at h1
  dsimp only [normSqH] at hG_le ⊢
  linarith [h1, hG_le]

private lemma toReal_inner_halfSpace_ratio_comm_tanBessel {n : ℕ} (r_prev s t : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (htm : t ≤ (2 * m : ℝ))
    (htot : t + (s - 1 - r_prev) ≤ (2 * m : ℝ))
    (a ϕ : C87.ChartSpace n → ℂ)
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hϕ_cd : ContDiff ℝ ∞ ϕ) (hϕ_cs : HasCompactSupport ϕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ {F G f : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        (∀ y : C87.ChartSpace n, y.2 < 0 → G y = ϕ y * TangentialBesselOp.tanBesselL2 t δ m f y) →
          |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G y -
              TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G w) y) ∂volume).re| ≤
            τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
              (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (t + (s - 1 - r_prev)) δ m f) := by
  obtain ⟨C, hC0, hC⟩ := inner_halfSpace_ratio_comm_tanBessel r_prev s t m hrp hsm htm htot a ϕ ha_cd ha_cs hϕ_cd hϕ_cs
  refine ⟨C, hC0, fun {δ} hδ {τ} hτ {F} {G} {f} hF hF_mem hG hG_mem hf hf_mem hG_eq => ?_⟩
  exact abs_re_setIntegral_le_of_enorm hC0 hτ
    (lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace r_prev m hrp hδ hF_mem).1)
    (lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace (t + (s - 1 - r_prev)) m htot hδ hf_mem).1)
    (hC hδ hF hF_mem hG hG_mem hf hf_mem hG_eq)

private lemma toReal_inner_halfSpace_ratio_comm_chartTanDeriv_split {n : ℕ} (r_prev s t : ℝ) (m : ℕ)
    (hrp : r_prev ≤ (2 * m : ℝ)) (hsm : s ≤ (2 * m : ℝ)) (htm : t ≤ (2 * m : ℝ))
    (htot : t + (s - r_prev) ≤ (2 * m : ℝ))
    (i : Fin (2 * n - 1)) (a ψ₁ ψ₂ : C87.ChartSpace n → ℂ)
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hψ₁_cd : ContDiff ℝ ∞ ψ₁) (hψ₁_cs : HasCompactSupport ψ₁)
    (hψ₂_cd : ContDiff ℝ ∞ ψ₂) (hψ₂_cs : HasCompactSupport ψ₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ {F G_tot G_f : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace G_tot → MemLp G_tot 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ContDiff ℝ ∞ G_f → HasCompactSupport G_f →
        (∀ y : C87.ChartSpace n, y.2 < 0 →
          G_tot y = ψ₁ y * TangentialBesselOp.tanBesselL2 t δ m G_f y +
            ψ₂ y * TangentialBesselOp.tanBesselL2 t δ m (BoundaryCoords.chartTanDeriv i G_f) y) →
          |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (a y * TangentialBesselOp.tanBesselL2 s δ m G_tot y -
              TangentialBesselOp.tanBesselL2 s δ m (fun w => a w * G_tot w) y) ∂volume).re| ≤
            τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
              (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (t + (s - r_prev)) δ m G_f) := by
  obtain ⟨C, hC0, hC⟩ := inner_halfSpace_ratio_comm_chartTanDeriv_split r_prev s t m hrp hsm htm htot i a ψ₁ ψ₂
    ha_cd ha_cs hψ₁_cd hψ₁_cs hψ₂_cd hψ₂_cs
  refine ⟨C, hC0, fun {δ} hδ {τ} hτ {F} {G_tot} {G_f} hF hF_mem hG hG_mem hGf_cd hGf_cs hG_eq => ?_⟩
  have hGf_mem : MemLp G_f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hGf_cd.continuous.memLp_of_hasCompactSupport hGf_cs : MemLp _ 2 volume).restrict _
  exact abs_re_setIntegral_le_of_enorm hC0 hτ
    (lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace r_prev m hrp hδ hF_mem).1)
    (lintegral_normSq_lt_top_of_memLp (memLp_tanBesselL2_halfSpace (t + (s - r_prev)) m htot hδ hGf_mem).1)
    (hC hδ hF hF_mem hG hG_mem hGf_cd hGf_cs hG_eq)

open Classical in
private lemma contDiff_cutoff_chart {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) :
    let χtd : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then χ (sys.Ψinv y) else 0
    ContDiff ℝ ∞ χtd ∧ HasCompactSupport χtd ∧ tsupport χtd ⊆ sys.Ψ '' U := by
  intro χtd
  let K : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ
  have hK_sub_U : K ⊆ sys.Ψ '' U := Set.image_mono hχ_sub
  have hK_sub_Uc : K ⊆ sys.Ψ '' sys.Uc := hK_sub_U.trans (Set.image_mono hU_sub)
  have hK_comp : IsCompact K :=
    hχ_cs.isCompact.image_of_continuousOn
      (sys.smooth_Ψ.continuousOn.mono (hχ_sub.trans hU_sub))
  let W : Set (C87.ChartSpace n) := Kᶜ
  have hW : IsOpen W := hK_comp.isClosed.isOpen_compl
  have hcover : sys.Ψ '' sys.Uc ∪ W = Set.univ := by
    ext y
    by_cases hy : y ∈ K
    · simp [hK_sub_Uc hy]
    · simp [W, hy]
  have hcd : ContDiff ℝ ∞ χtd := by
    rw [← contDiffOn_univ, ← hcover]
    refine ((sys.isOpen_image.union hW).contDiffOn_iff).mpr fun y hy => ?_
    rcases hy with hyUc | hyW
    · have h1 : ContDiffOn ℝ ∞ (fun w => χ (sys.Ψinv w)) (sys.Ψ '' sys.Uc) :=
        hχ_cd.comp_contDiffOn sys.smooth_Ψinv
      exact ((h1.congr fun w hw => by dsimp only [χtd]; split_ifs; simp_all).contDiffAt
        (sys.isOpen_image.mem_nhds hyUc)).contDiffWithinAt
    · have h1 : ContDiffOn ℝ ∞ (fun _ : C87.ChartSpace n => (0 : ℝ)) W := contDiffOn_const
      refine ((h1.congr fun w hw => ?_).contDiffAt (hW.mem_nhds hyW)).contDiffWithinAt
      dsimp only [χtd]
      split_ifs with hwUc
      · have hw_not : sys.Ψinv w ∉ tsupport χ := by
          intro hmem
          exact hw ⟨sys.Ψinv w, hmem, sys.right_inv hwUc⟩
        exact image_eq_zero_of_notMem_tsupport hw_not
      · rfl
  have hsupp : Function.support χtd ⊆ K := fun y hy => by
    by_contra hyK
    apply hy
    dsimp only [χtd]
    split_ifs with hyUc
    · have hnot : sys.Ψinv y ∉ tsupport χ := fun hm => hyK ⟨sys.Ψinv y, hm, sys.right_inv hyUc⟩
      exact image_eq_zero_of_notMem_tsupport hnot
    · rfl
  have hts : tsupport χtd ⊆ K := closure_minimal hsupp hK_comp.isClosed
  exact ⟨hcd, hK_comp.of_isClosed_subset (isClosed_tsupport χtd) hts, hts.trans hK_sub_U⟩

private lemma partialChart_mul_leibniz {n : ℕ} (μ : Fin (2 * n))
    {a g : C87.ChartSpace n → ℂ} {y : C87.ChartSpace n}
    (ha : DifferentiableAt ℝ a y) (hg : DifferentiableAt ℝ g y) :
    C87.partialChart μ (fun z => a z * g z) y =
      C87.partialChart μ a y * g y + a y * C87.partialChart μ g y := by
  unfold C87.partialChart
  rw [show (fun z => a z * g z) = a * g from rfl, fderiv_mul ha hg]
  simp [smul_eq_mul]
  ring

private lemma chartTanDeriv_mul_leibniz {n : ℕ} (i : Fin (2 * n - 1))
    {a g : C87.ChartSpace n → ℂ} {y : C87.ChartSpace n}
    (ha : DifferentiableAt ℝ a y) (hg : DifferentiableAt ℝ g y) :
    BoundaryCoords.chartTanDeriv i (fun z => a z * g z) y =
      BoundaryCoords.chartTanDeriv i a y * g y + a y * BoundaryCoords.chartTanDeriv i g y :=
  partialChart_mul_leibniz ⟨i.1, by have := i.isLt; omega⟩ ha hg

private lemma chartNormDeriv_mul_leibniz {n : ℕ} (hn : 1 ≤ n)
    {a g : C87.ChartSpace n → ℂ} {y : C87.ChartSpace n}
    (ha : DifferentiableAt ℝ a y) (hg : DifferentiableAt ℝ g y) :
    BoundaryCoords.chartNormDeriv hn (fun z => a z * g z) y =
      BoundaryCoords.chartNormDeriv hn a y * g y + a y * BoundaryCoords.chartNormDeriv hn g y :=
  partialChart_mul_leibniz (C87.chartNormalIdx hn) ha hg

private lemma sliceCCInf_add {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SliceCCInfOnHalfSpace f) (hg : SliceCCInfOnHalfSpace g) :
    SliceCCInfOnHalfSpace (fun w => f w + g w) :=
  ⟨(hf.1.add hg.1).congr (Filter.Eventually.of_forall fun w => by by_cases hw : w.2 < 0 <;> simp [hw]),
    fun r hr => ⟨(hf.2 r hr).1.add (hg.2 r hr).1, (hf.2 r hr).2.add (hg.2 r hr).2⟩⟩

private lemma sliceCCInf_sub {n : ℕ} {f g : C87.ChartSpace n → ℂ}
    (hf : SliceCCInfOnHalfSpace f) (hg : SliceCCInfOnHalfSpace g) :
    SliceCCInfOnHalfSpace (fun w => f w - g w) :=
  ⟨(hf.1.sub hg.1).congr (Filter.Eventually.of_forall fun w => by by_cases hw : w.2 < 0 <;> simp [hw]),
    fun r hr => ⟨(hf.2 r hr).1.sub (hg.2 r hr).1, (hf.2 r hr).2.sub (hg.2 r hr).2⟩⟩

private lemma hasCompactSupport_sum {E α β : Type*} [TopologicalSpace E] [AddCommMonoid β]
    [TopologicalSpace β] {s : Finset α} {f : α → E → β} (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact HasCompactSupport.zero
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma tanBesselL2_add_halfSpace {n : ℕ} (t δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : t ≤ (2 * m : ℝ)) {f g : C87.ChartSpace n → ℂ}
    (hf : SliceCCInfOnHalfSpace f) (hg : SliceCCInfOnHalfSpace g)
    {y : C87.ChartSpace n} (hy : y.2 < 0) :
    TangentialBesselOp.tanBesselL2 t δ m (fun w => f w + g w) y =
      TangentialBesselOp.tanBesselL2 t δ m f y + TangentialBesselOp.tanBesselL2 t δ m g y := by
  have hfg : SliceCCInfOnHalfSpace (fun w => f w + g w) := sliceCCInf_add hf hg
  have hf_int : Integrable (fun x' => f (x', y.2)) volume :=
    (hf.2 y.2 hy).1.continuous.integrable_of_hasCompactSupport (hf.2 y.2 hy).2
  have hg_int : Integrable (fun x' => g (x', y.2)) volume :=
    (hg.2 y.2 hy).1.continuous.integrable_of_hasCompactSupport (hg.2 y.2 hy).2
  obtain ⟨hfs_int, _, hTf, _, _⟩ := tanBesselL2_slice_props hf hδ m hm y.2 hy
  obtain ⟨hgs_int, _, hTg, _, _⟩ := tanBesselL2_slice_props hg hδ m hm y.2 hy
  obtain ⟨_, _, hTfg, _, _⟩ := tanBesselL2_slice_props hfg hδ m hm y.2 hy
  have h1 := hTfg y.1
  have h2 := hTf y.1
  have h3 := hTg y.1
  simp only [Prod.mk.eta] at h1 h2 h3
  rw [h1, h2, h3]
  have hhat : (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
        fourierHat (fun x' => f (x', y.2) + g (x', y.2)) ξ) =
      fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' => f (x', y.2)) ξ +
        TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' => g (x', y.2)) ξ := by
    ext ξ
    have hc_exp : Continuous fun x' : C87.TangentialSpace (2 * n - 1) =>
        Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) := by fun_prop
    have hadd_f : fourierHat (fun x' => f (x', y.2) + g (x', y.2)) ξ =
        fourierHat (fun x' => f (x', y.2)) ξ + fourierHat (fun x' => g (x', y.2)) ξ := by
      unfold fourierHat
      have hm1 : Integrable (fun x' => Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * f (x', y.2)) volume := by
        refine Integrable.mono' hf_int.norm (hc_exp.aestronglyMeasurable.mul hf_int.aestronglyMeasurable) ?_
        filter_upwards with x'
        rw [norm_mul, show (-Complex.I * ↑(inner ℝ x' ξ)) = ↑(-inner ℝ x' ξ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      have hm2 : Integrable (fun x' => Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * g (x', y.2)) volume := by
        refine Integrable.mono' hg_int.norm (hc_exp.aestronglyMeasurable.mul hg_int.aestronglyMeasurable) ?_
        filter_upwards with x'
        rw [norm_mul, show (-Complex.I * ↑(inner ℝ x' ξ)) = ↑(-inner ℝ x' ξ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
      simp_rw [mul_add]
      exact integral_add hm1 hm2
    rw [hadd_f, mul_add]
  rw [hhat]
  unfold fourierInvHat
  have hc_exp2 : Continuous fun ξ : C87.TangentialSpace (2 * n - 1) =>
      Complex.exp (Complex.I * ↑(inner ℝ y.1 ξ)) := by fun_prop
  have hk1 : Integrable (fun ξ => Complex.exp (Complex.I * ↑(inner ℝ y.1 ξ)) *
      (TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' => f (x', y.2)) ξ))
      (dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
    refine Integrable.mono' hfs_int.norm (hc_exp2.aestronglyMeasurable.mul hfs_int.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [norm_mul, show (Complex.I * ↑(inner ℝ y.1 ξ)) = ↑(inner ℝ y.1 ξ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have hk2 : Integrable (fun ξ => Complex.exp (Complex.I * ↑(inner ℝ y.1 ξ)) *
      (TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' => g (x', y.2)) ξ))
      (dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
    refine Integrable.mono' hgs_int.norm (hc_exp2.aestronglyMeasurable.mul hgs_int.aestronglyMeasurable) ?_
    filter_upwards with ξ
    rw [norm_mul, show (Complex.I * ↑(inner ℝ y.1 ξ)) = ↑(inner ℝ y.1 ξ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  simp_rw [mul_add]
  exact integral_add hk1 hk2

private lemma tanBesselL2_const_mul_halfSpace {n : ℕ} (t δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : t ≤ (2 * m : ℝ)) (c : ℂ) {f : C87.ChartSpace n → ℂ} (hf : SliceCCInfOnHalfSpace f)
    {y : C87.ChartSpace n} (hy : y.2 < 0) :
    TangentialBesselOp.tanBesselL2 t δ m (fun w => c * f w) y =
      c * TangentialBesselOp.tanBesselL2 t δ m f y := by
  have hcf : SliceCCInfOnHalfSpace (fun w => c * f w) := by
    refine ⟨?_, fun r hr => ⟨contDiff_const.mul (hf.2 r hr).1, (hf.2 r hr).2.mul_left⟩⟩
    have hfn : (fun w : C87.ChartSpace n => if w.2 < 0 then c * f w else 0) =
        fun w => c * (if w.2 < 0 then f w else 0) := funext fun w => by by_cases hw : w.2 < 0 <;> simp [hw]
    rw [hfn]; exact aestronglyMeasurable_const.mul hf.1
  obtain ⟨_, _, hTf, _, _⟩ := tanBesselL2_slice_props hf hδ m hm y.2 hy
  obtain ⟨_, _, hTcf, _, _⟩ := tanBesselL2_slice_props hcf hδ m hm y.2 hy
  have h1 := hTcf y.1
  have h2 := hTf y.1
  simp only [Prod.mk.eta] at h1 h2
  rw [h1, h2]
  have hhat : (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' => c * f (x', y.2)) ξ) =
      fun ξ => c * (TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' => f (x', y.2)) ξ) := by
    ext ξ
    have hc : fourierHat (fun x' => c * f (x', y.2)) ξ = c * fourierHat (fun x' => f (x', y.2)) ξ := by
      unfold fourierHat
      simp_rw [show ∀ x', Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * (c * f (x', y.2)) =
        c * (Complex.exp (-Complex.I * ↑(inner ℝ x' ξ)) * f (x', y.2)) from fun x' => by ring]
      exact integral_const_mul _ _
    rw [hc]; ring
  rw [hhat]
  unfold fourierInvHat
  simp_rw [show ∀ ξ, Complex.exp (Complex.I * ↑(inner ℝ y.1 ξ)) *
      (c * (TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' => f (x', y.2)) ξ)) =
      c * (Complex.exp (Complex.I * ↑(inner ℝ y.1 ξ)) *
        (TangentialBesselOp.tanRegSymbol t δ m ξ * fourierHat (fun x' => f (x', y.2)) ξ)) from fun ξ => by ring]
  exact integral_const_mul _ _

private lemma tanBesselL2_sum_halfSpace {n : ℕ} (t δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : t ≤ (2 * m : ℝ)) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → C87.ChartSpace n → ℂ) (hf : ∀ i ∈ s, SliceCCInfOnHalfSpace (f i))
    {y : C87.ChartSpace n} (hy : y.2 < 0) :
    TangentialBesselOp.tanBesselL2 t δ m (fun w => ∑ i ∈ s, f i w) y =
      ∑ i ∈ s, TangentialBesselOp.tanBesselL2 t δ m (f i) y := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : SliceCCInfOnHalfSpace (fun _ : C87.ChartSpace n => (0 : ℂ)) :=
      ⟨by simp only [ite_self]; exact aestronglyMeasurable_const,
        fun _ _ => ⟨contDiff_const, HasCompactSupport.zero⟩⟩
    have := tanBesselL2_const_mul_halfSpace t δ m hδ hm 0 h0 hy
    simpa using this
  | insert a s ha ih =>
    have hsum_slice : SliceCCInfOnHalfSpace (fun w => ∑ i ∈ s, f i w) := by
      refine ⟨?_, fun r hr => ?_⟩
      · have : (fun w : C87.ChartSpace n => if w.2 < 0 then ∑ i ∈ s, f i w else 0) =
            fun w => ∑ i ∈ s, if w.2 < 0 then f i w else 0 := by ext w; split_ifs <;> simp
        rw [this]
        exact Finset.aestronglyMeasurable_fun_sum s fun i hi => (hf i (Finset.mem_insert_of_mem hi)).1
      · refine ⟨ContDiff.sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).2 r hr |>.1, ?_⟩
        exact hasCompactSupport_sum fun i hi => (hf i (Finset.mem_insert_of_mem hi)).2 r hr |>.2
    have heq : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w :=
      funext fun w => Finset.sum_insert ha
    rw [heq, Finset.sum_insert ha, tanBesselL2_add_halfSpace t δ m hδ hm
      (hf a (Finset.mem_insert_self a s)) hsum_slice hy,
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private noncomputable def T_tan {n : ℕ} (r δ : ℝ) (m : ℕ) (χtd : C87.ChartSpace n → ℝ)
    (f : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * f w) y

private lemma memLp_T_tan {n : ℕ} (r δ : ℝ) (m : ℕ) (hm : r ≤ (2 * m : ℝ)) (hδ : 0 < δ)
    {χtd : C87.ChartSpace n → ℝ} (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    {f : C87.ChartSpace n → ℂ} (hf_mem : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    MemLp (T_tan r δ m χtd f) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
  memLp_mul_bounded (Complex.ofRealCLM.contDiff.comp hχtd_cd)
    (hχtd_cs.comp_left Complex.ofReal_zero)
    (memLp_tanBesselL2_halfSpace r m hm hδ
      (memLp_mul_bounded (Complex.ofRealCLM.contDiff.comp hχtd_cd)
        (hχtd_cs.comp_left Complex.ofReal_zero) hf_mem)).1

private noncomputable def evalFirstOrderOp {n : ℕ} {Iout Iin : Type} [Fintype Iin]
    (hn : 1 ≤ n) (aFn : C87.ChartSpace n → ℂ) (S_mat : Matrix Iout Iin ℂ)
    (DTan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout Iin ℂ)
    (DZero : C87.ChartSpace n → Matrix Iout Iin ℂ)
    (v : Iin → C87.ChartSpace n → ℂ) (a : Iout) (y : C87.ChartSpace n) : ℂ :=
  aFn y * (S_mat.mulVec (fun b => BoundaryCoords.chartNormDeriv hn (v b) y)) a +
    (∑ i : Fin (2 * n - 1), (DTan i y).mulVec (fun b => BoundaryCoords.chartTanDeriv i (v b) y) a) +
    (DZero y).mulVec (fun b => v b y) a

private lemma evalFirstOrderOp_eqOn_halfSpace {n : ℕ} {Iout Iin : Type} [Fintype Iin]
    (hn : 1 ≤ n) (aFn : C87.ChartSpace n → ℂ) (S_mat : Matrix Iout Iin ℂ)
    (DTan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout Iin ℂ)
    (DZero : C87.ChartSpace n → Matrix Iout Iin ℂ)
    {v₁ v₂ : Iin → C87.ChartSpace n → ℂ}
    (heq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → v₁ b y = v₂ b y)
    (a : Iout) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    evalFirstOrderOp hn aFn S_mat DTan DZero v₁ a y =
      evalFirstOrderOp hn aFn S_mat DTan DZero v₂ a y := by
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  have hderiv : ∀ μ (b : Iin), C87.partialChart μ (v₁ b) y = C87.partialChart μ (v₂ b) y := fun μ b => by
    have hev : v₁ b =ᶠ[𝓝 y] v₂ b :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, heq b⟩
    simp [C87.partialChart, hev.fderiv_eq]
  unfold evalFirstOrderOp
  congr 1
  · congr 1
    · congr 2; ext b; exact hderiv _ b
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1; ext b; exact hderiv _ b
  · congr 1; ext b; exact heq b y hy

private lemma evalFirstOrderOp_smul_real {n : ℕ} {Iout Iin : Type} [Fintype Iin]
    (hn : 1 ≤ n) (aFn : C87.ChartSpace n → ℂ) (S_mat : Matrix Iout Iin ℂ)
    (DTan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout Iin ℂ)
    (DZero : C87.ChartSpace n → Matrix Iout Iin ℂ)
    {η : C87.ChartSpace n → ℝ} (hη_cd : ContDiff ℝ ∞ η)
    {v : Iin → C87.ChartSpace n → ℂ} {y : C87.ChartSpace n}
    (hv_diff : ∀ b, DifferentiableAt ℝ (v b) y) (a : Iout) :
    evalFirstOrderOp hn aFn S_mat DTan DZero (fun b z => (η z : ℂ) * v b z) a y =
      (η y : ℂ) * evalFirstOrderOp hn aFn S_mat DTan DZero v a y +
        aFn y * (S_mat.mulVec (fun b => BoundaryCoords.chartNormDeriv hn (fun z => (η z : ℂ)) y * v b y)) a +
        ∑ i : Fin (2 * n - 1),
          (DTan i y).mulVec (fun b => BoundaryCoords.chartTanDeriv i (fun z => (η z : ℂ)) y * v b y) a := by
  have hη_da : DifferentiableAt ℝ (fun z => (η z : ℂ)) y :=
    (Complex.ofRealCLM.contDiff.comp hη_cd).differentiable (by simp) y
  unfold evalFirstOrderOp
  simp_rw [Matrix.mulVec, dotProduct]
  have hnorm : ∀ b, BoundaryCoords.chartNormDeriv hn (fun z => (η z : ℂ) * v b z) y =
      BoundaryCoords.chartNormDeriv hn (fun z => (η z : ℂ)) y * v b y +
        (η y : ℂ) * BoundaryCoords.chartNormDeriv hn (v b) y :=
    fun b => chartNormDeriv_mul_leibniz hn hη_da (hv_diff b)
  have htan : ∀ i b, BoundaryCoords.chartTanDeriv i (fun z => (η z : ℂ) * v b z) y =
      BoundaryCoords.chartTanDeriv i (fun z => (η z : ℂ)) y * v b y +
        (η y : ℂ) * BoundaryCoords.chartTanDeriv i (v b) y :=
    fun i b => chartTanDeriv_mul_leibniz i hη_da (hv_diff b)
  simp only [hnorm, htan, mul_add]
  simp_rw [Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_add, Finset.mul_sum]
  have h1 : (∑ x, aFn y * (S_mat a x * ((η y : ℂ) * BoundaryCoords.chartNormDeriv hn (v x) y))) =
      ∑ x, (η y : ℂ) * (aFn y * (S_mat a x * BoundaryCoords.chartNormDeriv hn (v x) y)) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have h2 : (∑ x, ∑ x_1, DTan x y a x_1 * ((η y : ℂ) * BoundaryCoords.chartTanDeriv x (v x_1) y)) =
      ∑ x, ∑ x_1, (η y : ℂ) * (DTan x y a x_1 * BoundaryCoords.chartTanDeriv x (v x_1) y) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h3 : (∑ x, DZero y a x * ((η y : ℂ) * v x y)) =
      ∑ x, (η y : ℂ) * (DZero y a x * v x y) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [h1, h2, h3]; ring

private lemma evalFirstOrderOp_recover_normal {n p q : ℕ}
    (S : C83.W9.Setting n) (hq1 : 1 ≤ q)
    (aFn : C87.ChartSpace n → ℂ) (data : BoundaryCoords.ChartDiffData n p q)
    (hS : 1 ≤ q → data.S1.conjTranspose * data.S1 + data.S2.conjTranspose * data.S2 = 1)
    (D1Tan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zero : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D2Tan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zero : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (v : FormIdx n p q → C87.ChartSpace n → ℂ) (b : FormIdx n p q) (y : C87.ChartSpace n) :
    aFn y * BoundaryCoords.chartNormDeriv S.hn (v b) y =
      (data.S1.conjTranspose.mulVec (fun a => evalFirstOrderOp S.hn aFn data.S1 D1Tan D1Zero v a y -
          (∑ i : Fin (2 * n - 1), (D1Tan i y).mulVec (fun c => BoundaryCoords.chartTanDeriv i (v c) y) a) -
          (D1Zero y).mulVec (fun c => v c y) a)) b +
        (data.S2.conjTranspose.mulVec (fun a => evalFirstOrderOp S.hn aFn data.S2 D2Tan D2Zero v a y -
          (∑ i : Fin (2 * n - 1), (D2Tan i y).mulVec (fun c => BoundaryCoords.chartTanDeriv i (v c) y) a) -
          (D2Zero y).mulVec (fun c => v c y) a)) b := by
  let vt : FormIdx n p q → ℂ := fun c => BoundaryCoords.chartNormDeriv S.hn (v c) y
  have h1 : (fun a => evalFirstOrderOp S.hn aFn data.S1 D1Tan D1Zero v a y -
      (∑ i : Fin (2 * n - 1), (D1Tan i y).mulVec (fun c => BoundaryCoords.chartTanDeriv i (v c) y) a) -
      (D1Zero y).mulVec (fun c => v c y) a) = aFn y • data.S1.mulVec vt := by
    ext a; simp only [evalFirstOrderOp, vt, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; ring
  have h2 : (fun a => evalFirstOrderOp S.hn aFn data.S2 D2Tan D2Zero v a y -
      (∑ i : Fin (2 * n - 1), (D2Tan i y).mulVec (fun c => BoundaryCoords.chartTanDeriv i (v c) y) a) -
      (D2Zero y).mulVec (fun c => v c y) a) = aFn y • data.S2.mulVec vt := by
    ext a; simp only [evalFirstOrderOp, vt, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; ring
  rw [h1, h2, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_add, ← Pi.add_apply, ← Matrix.add_mulVec, hS hq1,
    Matrix.one_mulVec]

private lemma partialChart_T_tan_comm_eq {n : ℕ} (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ)
    (hm : r ≤ (2 * m : ℝ)) {χtd : C87.ChartSpace n → ℝ} (hχtd_cd : ContDiff ℝ ∞ χtd)
    (hχtd_cs : HasCompactSupport χtd) {f G : C87.ChartSpace n → ℂ}
    (hG_cd : ContDiff ℝ ∞ G) (hG_cs : HasCompactSupport G)
    (heq : ∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y)
    (μ : Fin (2 * n)) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    C87.partialChart μ (T_tan r δ m χtd f) y -
        T_tan r δ m χtd (C87.partialChart μ G) y =
      C87.partialChart μ (fun z => (χtd z : ℂ)) y *
          TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G w) y +
        (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
          (fun w => C87.partialChart μ (fun z => (χtd z : ℂ)) w * G w) y := by
  let χtdC : C87.ChartSpace n → ℂ := fun z => (χtd z : ℂ)
  have hχtdC_cd : ContDiff ℝ ∞ χtdC := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχtdC_cs : HasCompactSupport χtdC := hχtd_cs.comp_left Complex.ofReal_zero
  let χG : C87.ChartSpace n → ℂ := fun w => χtdC w * G w
  have hχG_cd : ContDiff ℝ ∞ χG := hχtdC_cd.mul hG_cd
  have hχG_cs : HasCompactSupport χG := hχtdC_cs.mul_right
  have heq_χ : ∀ w : C87.ChartSpace n, w.2 < 0 → (χtd w : ℂ) * f w = χG w := fun w hw => by
    simp [χG, χtdC, heq w hw]
  have hT_eq : ∀ w : C87.ChartSpace n, w.2 < 0 →
      T_tan r δ m χtd f w = χtdC w * TangentialBesselOp.tanBesselL2 r δ m χG w := fun w hw => by
    have hχG_slice := sliceCCInf_of_contDiff_hasCompactSupport hχG_cd hχG_cs
    simp only [T_tan, χtdC]
    rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm hχG_slice heq_χ hw]
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  have hev_T : T_tan r δ m χtd f =ᶠ[𝓝 y] fun w => χtdC w * TangentialBesselOp.tanBesselL2 r δ m χG w :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, hT_eq⟩
  have hL_diff : DifferentiableAt ℝ (TangentialBesselOp.tanBesselL2 r δ m χG) y := by
    let g := hχG_cs.toSchwartzMap hχG_cd
    have hev_m : TangentialBesselOp.tanBesselL2 r δ m χG =ᶠ[𝓝 y]
        TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, fun w hw => ?_⟩
      obtain ⟨_, _, hT_eq', _, _⟩ :=
        tanBesselL2_slice_props (sliceCCInf_of_contDiff_hasCompactSupport hχG_cd hχG_cs) hδ m hm w.2 hw
      have h1 := hT_eq' w.1
      simp only [Prod.mk.eta] at h1
      rw [h1, tangentialMultFn_eq_fourierInvHat]
      rfl
    have hm_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) r hδ.le m
    have hsch : TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g =
        (TangentialMultiplier.tangentialMultCLM (TangentialBesselOp.tanRegSymbol r δ m) g :
          C87.ChartSpace n → ℂ) :=
      funext fun z => (TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn hm_tg g z).symm
    have hdiff : DifferentiableAt ℝ
        (TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g) y := by
      rw [hsch]
      exact ((TangentialMultiplier.tangentialMultCLM (TangentialBesselOp.tanRegSymbol r δ m) g).smooth ⊤ |>.differentiable
        (by simp)) y
    exact hdiff.congr_of_eventuallyEq hev_m
  have hχC_da : DifferentiableAt ℝ χtdC y := (hχtdC_cd.differentiable (by simp)) y
  have hfd_T : C87.partialChart μ (T_tan r δ m χtd f) y =
      C87.partialChart μ χtdC y * TangentialBesselOp.tanBesselL2 r δ m χG y +
        χtdC y * C87.partialChart μ (TangentialBesselOp.tanBesselL2 r δ m χG) y := by
    change (fderiv ℝ (T_tan r δ m χtd f) y) (C87.chartBasisVec n μ) = _
    rw [hev_T.fderiv_eq]
    exact partialChart_mul_leibniz μ hχC_da hL_diff
  have hp_comm := partialChart_tanBesselL2_of_schwartz_eqOn r hδ m hm hχG_cd hχG_cs
    (fun _ _ => rfl) μ hy
  have hχG_deriv : C87.partialChart μ χG =
      fun w => C87.partialChart μ χtdC w * G w + χtdC w * C87.partialChart μ G w := by
    ext w
    exact partialChart_mul_leibniz μ
      ((hχtdC_cd.differentiable (by simp)) w) ((hG_cd.differentiable (by simp)) w)
  have h_s1 : SliceCCInfOnHalfSpace (fun w => C87.partialChart μ χtdC w * G w) := by
    have hcd1 : ContDiff ℝ ∞ (fun w => C87.partialChart μ χtdC w * G w) :=
      ((hχtdC_cd.fderiv_right (by simp)).clm_apply contDiff_const).mul hG_cd
    exact sliceCCInf_of_contDiff_hasCompactSupport hcd1 hG_cs.mul_left
  have h_s2 : SliceCCInfOnHalfSpace (fun w => χtdC w * C87.partialChart μ G w) := by
    have hcd2 : ContDiff ℝ ∞ (fun w => χtdC w * C87.partialChart μ G w) :=
      hχtdC_cd.mul ((hG_cd.fderiv_right (by simp)).clm_apply contDiff_const)
    exact sliceCCInf_of_contDiff_hasCompactSupport hcd2 hχtdC_cs.mul_right
  rw [hfd_T, hp_comm, hχG_deriv, tanBesselL2_add_halfSpace r δ m hδ hm h_s1 h_s2 hy]
  dsimp only [T_tan, χtdC, χG]
  ring

private lemma T_tan_add_halfSpace {n : ℕ} (r δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : r ≤ (2 * m : ℝ)) (χtd : C87.ChartSpace n → ℝ)
    (hχtd_cd : ContDiff ℝ ∞ χtd)
    {f g : C87.ChartSpace n → ℂ}
    (hf : SliceCCInfOnHalfSpace f) (hg : SliceCCInfOnHalfSpace g)
    {y : C87.ChartSpace n} (hy : y.2 < 0) :
    T_tan r δ m χtd (fun w => f w + g w) y = T_tan r δ m χtd f y + T_tan r δ m χtd g y := by
  have hχC : SliceCCInfOnHalfSpace (fun w => (χtd w : ℂ) * f w) := by
    refine ⟨?_, fun s hs => ⟨(Complex.ofRealCLM.contDiff.comp hχtd_cd).comp (contDiff_id.prodMk contDiff_const) |>.mul
      (hf.2 s hs).1, (hf.2 s hs).2.mul_left⟩⟩
    have hfn : (fun w : C87.ChartSpace n => if w.2 < 0 then (χtd w : ℂ) * f w else 0) =
        fun w => (χtd w : ℂ) * (if w.2 < 0 then f w else 0) :=
      funext fun w => by by_cases hw : w.2 < 0 <;> simp [hw]
    rw [hfn]; exact (Complex.ofRealCLM.continuous.comp hχtd_cd.continuous).aestronglyMeasurable.mul hf.1
  have hχG : SliceCCInfOnHalfSpace (fun w => (χtd w : ℂ) * g w) := by
    refine ⟨?_, fun s hs => ⟨(Complex.ofRealCLM.contDiff.comp hχtd_cd).comp (contDiff_id.prodMk contDiff_const) |>.mul
      (hg.2 s hs).1, (hg.2 s hs).2.mul_left⟩⟩
    have hfn : (fun w : C87.ChartSpace n => if w.2 < 0 then (χtd w : ℂ) * g w else 0) =
        fun w => (χtd w : ℂ) * (if w.2 < 0 then g w else 0) :=
      funext fun w => by by_cases hw : w.2 < 0 <;> simp [hw]
    rw [hfn]; exact (Complex.ofRealCLM.continuous.comp hχtd_cd.continuous).aestronglyMeasurable.mul hg.1
  have hmul : (fun w => (χtd w : ℂ) * (f w + g w)) =
      fun w => (χtd w : ℂ) * f w + (χtd w : ℂ) * g w := funext fun w => mul_add _ _ _
  dsimp only [T_tan]
  rw [hmul, tanBesselL2_add_halfSpace r δ m hδ hm hχC hχG hy, mul_add]

private lemma T_tan_sum_halfSpace {n : ℕ} (r δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : r ≤ (2 * m : ℝ)) (χtd : C87.ChartSpace n → ℝ)
    (hχtd_cd : ContDiff ℝ ∞ χtd)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → C87.ChartSpace n → ℂ)
    (hf : ∀ i ∈ s, SliceCCInfOnHalfSpace (f i))
    {y : C87.ChartSpace n} (hy : y.2 < 0) :
    T_tan r δ m χtd (fun w => ∑ i ∈ s, f i w) y = ∑ i ∈ s, T_tan r δ m χtd (f i) y := by
  have hχf : ∀ i ∈ s, SliceCCInfOnHalfSpace (fun w => (χtd w : ℂ) * f i w) := fun i hi => by
    refine ⟨?_, fun t ht => ⟨(Complex.ofRealCLM.contDiff.comp hχtd_cd).comp (contDiff_id.prodMk contDiff_const) |>.mul
      ((hf i hi).2 t ht).1, ((hf i hi).2 t ht).2.mul_left⟩⟩
    have hfn : (fun w : C87.ChartSpace n => if w.2 < 0 then (χtd w : ℂ) * f i w else 0) =
        fun w => (χtd w : ℂ) * (if w.2 < 0 then f i w else 0) :=
      funext fun w => by by_cases hw : w.2 < 0 <;> simp [hw]
    rw [hfn]; exact (Complex.ofRealCLM.continuous.comp hχtd_cd.continuous).aestronglyMeasurable.mul (hf i hi).1
  have hmul : (fun w => (χtd w : ℂ) * ∑ i ∈ s, f i w) =
      fun w => ∑ i ∈ s, (χtd w : ℂ) * f i w := funext fun w => Finset.mul_sum _ _ _
  dsimp only [T_tan]
  rw [hmul, tanBesselL2_sum_halfSpace r δ m hδ hm s _ hχf hy, Finset.mul_sum]

private lemma sliceCCInf_mul_contDiff {n : ℕ} {a f : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (hf : SliceCCInfOnHalfSpace f) :
    SliceCCInfOnHalfSpace (fun w => a w * f w) := by
  refine ⟨?_, fun s hs => ⟨(ha_cd.comp (contDiff_id.prodMk contDiff_const)).mul (hf.2 s hs).1,
    (hf.2 s hs).2.mul_left⟩⟩
  have hfn : (fun w : C87.ChartSpace n => if w.2 < 0 then a w * f w else 0) =
      fun w => a w * (if w.2 < 0 then f w else 0) :=
    funext fun w => by by_cases hw : w.2 < 0 <;> simp [hw]
  rw [hfn]; exact ha_cd.continuous.aestronglyMeasurable.mul hf.1

private lemma sliceCCInf_const_mul {n : ℕ} (c : ℂ) {f : C87.ChartSpace n → ℂ}
    (hf : SliceCCInfOnHalfSpace f) :
    SliceCCInfOnHalfSpace (fun w => c * f w) :=
  sliceCCInf_mul_contDiff contDiff_const hf

private lemma sliceCCInf_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → C87.ChartSpace n → ℂ)
    (hf : ∀ i ∈ s, SliceCCInfOnHalfSpace (f i)) :
    SliceCCInfOnHalfSpace (fun w => ∑ i ∈ s, f i w) := by
  refine ⟨?_, fun r hr => ⟨ContDiff.sum fun i hi => ((hf i hi).2 r hr).1,
    hasCompactSupport_sum fun i hi => ((hf i hi).2 r hr).2⟩⟩
  have hfn : (fun w : C87.ChartSpace n => if w.2 < 0 then ∑ i ∈ s, f i w else 0) =
      fun w => ∑ i ∈ s, if w.2 < 0 then f i w else 0 :=
    funext fun w => by split_ifs <;> simp
  rw [hfn]; exact Finset.aestronglyMeasurable_fun_sum s fun i hi => (hf i hi).1

private lemma memLp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → C87.ChartSpace n → ℂ)
    (hf : ∀ i ∈ s, MemLp (f i) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    MemLp (fun w => ∑ i ∈ s, f i w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero
  | insert a s ha ih =>
    have heq : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w :=
      funext fun w => Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma partialChart_T_tan_comm_L2_le {n : ℕ} (r_prev r ε : ℝ) (m : ℕ)
    (hr_le : r ≤ r_prev + ε) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (χtd : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (μ : Fin (2 * n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f G : C87.ChartSpace n → ℂ},
      ContDiff ℝ ∞ G → HasCompactSupport G →
      (∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y) →
        normSqH (fun y => C87.partialChart μ (T_tan r δ m χtd f) y -
            T_tan r δ m χtd (C87.partialChart μ G) y) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G) := by
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  let dχ : C87.ChartSpace n → ℂ := C87.partialChart μ (fun z => (χtd z : ℂ))
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hdχ_cd : ContDiff ℝ ∞ dχ := (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdχ_cs : HasCompactSupport dχ := by
    refine HasCompactSupport.of_support_subset_isCompact hχC_cs.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : (fun z => (χtd z : ℂ)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (fun z => (χtd z : ℂ)))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport (f := fun w => (χtd w : ℂ)) hz⟩
    exact hw (by simp [dχ, C87.partialChart, hev0.fderiv_eq])
  obtain ⟨B₁, hB₁_le⟩ := hdχ_cs.exists_bound_of_continuous hdχ_cd.continuous
  obtain ⟨B₂, hB₂_le⟩ := hχC_cs.exists_bound_of_continuous hχC_cd.continuous
  obtain ⟨C₁, hC₁0, hC₁⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs r m hm
  obtain ⟨C₂, hC₂0, hC₂⟩ := toReal_tanBesselL2_halfSpace_mul_le hdχ_cd hdχ_cs r m hm
  let B₁' : ℝ := max B₁ 0
  let B₂' : ℝ := max B₂ 0
  refine ⟨2 * (B₁' ^ 2 * C₁ + B₂' ^ 2 * C₂), by positivity, fun {δ} hδ {f} {G} hG_cd hG_cs heq => ?_⟩
  have hG_slice := sliceCCInf_of_contDiff_hasCompactSupport hG_cd hG_cs
  have hG_mem : MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hG_cd.continuous.memLp_of_hasCompactSupport hG_cs : MemLp _ 2 volume).restrict _
  have hT1_mem : MemLp (fun y => dχ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G w) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hdχ_cd hdχ_cs
      (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hχC_cd hχC_cs hG_mem)).1
  have hT2_mem : MemLp (fun y => (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (fun w => dχ w * G w) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hχC_cd hχC_cs
      (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hdχ_cd hdχ_cs hG_mem)).1
  have hcongr : normSqH (fun y => C87.partialChart μ (T_tan r δ m χtd f) y -
        T_tan r δ m χtd (C87.partialChart μ G) y) =
      normSqH (fun y => dχ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G w) y +
        (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (fun w => dχ w * G w) y) :=
    normSqH_congr_halfSpace fun y hy => partialChart_T_tan_comm_eq r hδ m hm hχtd_cd hχtd_cs hG_cd hG_cs heq μ hy
  rw [hcongr]
  have h1 := normSqH_bdd_mul_le (show (0 : ℝ) ≤ B₁' from le_max_right _ _)
    (fun y => (hB₁_le y).trans (le_max_left _ _))
    (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hχC_cd hχC_cs hG_mem)).1
  have h2 := normSqH_bdd_mul_le (show (0 : ℝ) ≤ B₂' from le_max_right _ _)
    (fun y => (hB₂_le y).trans (le_max_left _ _))
    (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hdχ_cd hdχ_cs hG_mem)).1
  have h1' : normSqH (TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G w)) ≤
      C₁ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G) :=
    (hC₁ hδ hG_slice hG_mem).trans (mul_le_mul_of_nonneg_left
      (toReal_tanBesselL2_halfSpace_mono_le hr_le m hre_le hδ hG_slice hG_mem) hC₁0)
  have h2' : normSqH (TangentialBesselOp.tanBesselL2 r δ m (fun w => dχ w * G w)) ≤
      C₂ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G) :=
    (hC₂ hδ hG_slice hG_mem).trans (mul_le_mul_of_nonneg_left
      (toReal_tanBesselL2_halfSpace_mono_le hr_le m hre_le hδ hG_slice hG_mem) hC₂0)
  calc normSqH (fun y => dχ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G w) y +
          (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (fun w => dχ w * G w) y)
      ≤ 2 * normSqH (fun y => dχ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G w) y) +
          2 * normSqH (fun y => (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (fun w => dχ w * G w) y) :=
        normSqH_add_le hT1_mem hT2_mem
    _ ≤ 2 * (B₁' ^ 2 * (C₁ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G))) +
          2 * (B₂' ^ 2 * (C₂ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G))) :=
        add_le_add (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h1' (sq_nonneg _))) (by norm_num))
          (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h2' (sq_nonneg _))) (by norm_num))
    _ = 2 * (B₁' ^ 2 * C₁ + B₂' ^ 2 * C₂) *
          normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G) := by ring

private lemma mul_T_tan_comm_L2_le {n : ℕ} (r : ℝ) (m : ℕ) (hm : r ≤ (2 * m : ℝ))
    (χtd : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (a : C87.ChartSpace n → ℂ) (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        normSqH (fun y => a y * T_tan r δ m χtd f y - T_tan r δ m χtd (fun w => a w * f w) y) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)) := by
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  obtain ⟨B, hB_le⟩ := hχC_cs.exists_bound_of_continuous hχC_cd.continuous
  obtain ⟨C, hC0, hC⟩ := toReal_tanBesselL2_halfSpace_comm_le ha_cd ha_cs r m hm
  let B' : ℝ := max B 0
  refine ⟨B' ^ 2 * C, by positivity, fun {δ} hδ {f} hf hf_mem => ?_⟩
  have hχf_slice : SliceCCInfOnHalfSpace (fun w => (χtd w : ℂ) * f w) :=
    sliceCCInf_mul_contDiff hχC_cd hf
  have hχf_mem : MemLp (fun w => (χtd w : ℂ) * f w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hχC_cd hχC_cs hf_mem
  have hpt : (fun y => a y * T_tan r δ m χtd f y - T_tan r δ m χtd (fun w => a w * f w) y) =
      fun y => (χtd y : ℂ) * (a y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * f w) y -
        TangentialBesselOp.tanBesselL2 r δ m (fun w => a w * ((χtd w : ℂ) * f w)) y) := by
    ext y
    dsimp only [T_tan]
    rw [show (fun w => (χtd w : ℂ) * (a w * f w)) = fun w => a w * ((χtd w : ℂ) * f w) by ext w; ring]
    ring
  rw [hpt]
  calc normSqH (fun y => (χtd y : ℂ) * _)
      ≤ B' ^ 2 * normSqH (fun y => a y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * f w) y -
          TangentialBesselOp.tanBesselL2 r δ m (fun w => a w * ((χtd w : ℂ) * f w)) y) :=
        normSqH_bdd_mul_le (le_max_right _ _) (fun y => (hB_le y).trans (le_max_left _ _))
          ((memLp_mul_bounded ha_cd ha_cs (memLp_tanBesselL2_halfSpace r m hm hδ hχf_mem).1).sub
            (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded ha_cd ha_cs hχf_mem)).1)
    _ ≤ B' ^ 2 * (C * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w))) := by
        gcongr
        exact hC hδ hχf_slice hχf_mem
    _ = B' ^ 2 * C * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)) := by
        ring

private lemma recover_normal_piece_L2_le {n p q : ℕ} (_S : C83.W9.Setting n)
    (r_prev r ε : ℝ) (m : ℕ) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (χtd : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    {Ideg : Type} [Fintype Ideg] [DecidableEq Ideg]
    (DTan_deg : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DZero_deg : C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (hDT_cd : ∀ i a' c, ContDiff ℝ ∞ (fun y => DTan_deg i y a' c))
    (hDT_cs : ∀ i a' c, HasCompactSupport (fun y => DTan_deg i y a' c))
    (hDZ_cd : ∀ a' c, ContDiff ℝ ∞ (fun y => DZero_deg y a' c))
    (hDZ_cs : ∀ a' c, HasCompactSupport (fun y => DZero_deg y a' c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ (G_W : FormIdx n p q → C87.ChartSpace n → ℂ)
        (D_fun : Ideg → C87.ChartSpace n → ℂ),
        (∀ c, ContDiff ℝ ∞ (G_W c) ∧ HasCompactSupport (G_W c)) →
        (∀ a', SliceCCInfOnHalfSpace (D_fun a') ∧
          MemLp (D_fun a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
        ∀ a' : Ideg,
          normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w =>
              (χtd w : ℂ) * D_fun a' w -
                (∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q,
                  ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) -
                (∑ c : FormIdx n p q, ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w))) ≤
            C * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D_fun a')) +
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
  have hr_le : r ≤ r_prev + ε := by linarith
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  have hrp_le : r_prev ≤ (2 * m : ℝ) := hr_lo.trans hm
  have hr1_le_rp : r - 1 ≤ r_prev := by linarith
  have hr1_le_rpe : r - 1 ≤ r_prev + ε := by linarith
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  obtain ⟨Cχ, hCχ0, hCχ⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs r_prev m hrp_le
  have hM_ex : ∀ p_idx : Ideg × Fin (2 * n - 1) × FormIdx n p q, ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ {G : C87.ChartSpace n → ℂ}, ContDiff ℝ ∞ G → HasCompactSupport G →
        normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun z =>
            ((χtd z : ℂ) * DTan_deg p_idx.2.1 z p_idx.1 p_idx.2.2) *
              BoundaryCoords.chartTanDeriv p_idx.2.1 G z)) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 r δ m G) := fun p_idx => by
    simpa only [sub_add_cancel] using
      toReal_tanBesselL2_halfSpace_chartTanDeriv_le (hχC_cd.mul (hDT_cd p_idx.2.1 p_idx.1 p_idx.2.2))
        (hDT_cs p_idx.2.1 p_idx.1 p_idx.2.2).mul_left p_idx.2.1 (r - 1) m (by linarith)
  choose M hM0 hM using hM_ex
  have hZ_ex : ∀ p_idx : Ideg × FormIdx n p q, ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ {f : C87.ChartSpace n → ℂ}, SliceCCInfOnHalfSpace f →
        MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun z =>
              ((χtd z : ℂ) * DZero_deg z p_idx.1 p_idx.2) * f z)) ≤
            C * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m f) := fun p_idx =>
    toReal_tanBesselL2_halfSpace_mul_le (hχC_cd.mul (hDZ_cd p_idx.1 p_idx.2))
      (hDZ_cs p_idx.1 p_idx.2).mul_left (r - 1) m (by linarith)
  choose Z hZ0 hZ using hZ_ex
  let Nq : ℝ := (Fintype.card (FormIdx n p q) : ℝ)
  let Ntan : ℝ := (Fintype.card (Fin (2 * n - 1)) : ℝ)
  let M_tot : ℝ := ∑ p_idx : Ideg × Fin (2 * n - 1) × FormIdx n p q, M p_idx
  let Z_tot : ℝ := ∑ p_idx : Ideg × FormIdx n p q, Z p_idx
  refine ⟨3 * max Cχ (Ntan * Nq * M_tot + Nq * Z_tot), by positivity, fun {δ} hδ G_W D_fun hGW hD a' => ?_⟩
  have hGW_sl : ∀ c, SliceCCInfOnHalfSpace (G_W c) := fun c =>
    sliceCCInf_of_contDiff_hasCompactSupport (hGW c).1 (hGW c).2
  have hGW_mem : ∀ c, MemLp (G_W c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
    ((hGW c).1.continuous.memLp_of_hasCompactSupport (hGW c).2 : MemLp _ 2 volume).restrict _
  have hvtan_cd : ∀ i c, ContDiff ℝ ∞ (BoundaryCoords.chartTanDeriv i (G_W c)) := fun i c => by
    unfold BoundaryCoords.chartTanDeriv C87.partialChart
    exact ((hGW c).1.fderiv_right (by simp)).clm_apply contDiff_const
  have hvtan_cs : ∀ i c, HasCompactSupport (BoundaryCoords.chartTanDeriv i (G_W c)) := fun i c => by
    refine HasCompactSupport.of_support_subset_isCompact (hGW c).2.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G_W c =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (G_W c))ᶜ, (isClosed_tsupport (G_W c)).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [BoundaryCoords.chartTanDeriv, C87.partialChart, hev0.fderiv_eq])
  have hvtan_sl : ∀ i c, SliceCCInfOnHalfSpace (BoundaryCoords.chartTanDeriv i (G_W c)) := fun i c =>
    sliceCCInf_of_contDiff_hasCompactSupport (hvtan_cd i c) (hvtan_cs i c)
  have hvtan_mem : ∀ i c, MemLp (BoundaryCoords.chartTanDeriv i (G_W c)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun i c =>
    ((hvtan_cd i c).continuous.memLp_of_hasCompactSupport (hvtan_cs i c) : MemLp _ 2 volume).restrict _
  have hx1_sl := sliceCCInf_mul_contDiff hχC_cd (hD a').1
  have hx2_sl : ∀ i c, SliceCCInfOnHalfSpace
      (fun w => ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) :=
    fun i c => sliceCCInf_mul_contDiff (hχC_cd.mul (hDT_cd i a' c)) (hvtan_sl i c)
  have hx3_sl : ∀ c, SliceCCInfOnHalfSpace
      (fun w => ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w) :=
    fun c => sliceCCInf_mul_contDiff (hχC_cd.mul (hDZ_cd a' c)) (hGW_sl c)
  have h2s := sliceCCInf_sum Finset.univ _ fun i _ => sliceCCInf_sum Finset.univ _ fun c _ => hx2_sl i c
  have h3s := sliceCCInf_sum Finset.univ _ fun c _ => hx3_sl c
  have h12 : SliceCCInfOnHalfSpace (fun w => (χtd w : ℂ) * D_fun a' w -
      ∑ i, ∑ c, ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) :=
    sliceCCInf_sub hx1_sl h2s
  have h_eq : ∀ y : C87.ChartSpace n, y.2 < 0 →
      TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * D_fun a' w -
          (∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q,
            ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) -
          (∑ c : FormIdx n p q, ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w)) y =
        TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * D_fun a' w) y +
          (-∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q,
            TangentialBesselOp.tanBesselL2 (r - 1) δ m
              (fun w => ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) y) +
          (-∑ c : FormIdx n p q,
            TangentialBesselOp.tanBesselL2 (r - 1) δ m
              (fun w => ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w) y) := fun y hy => by
    have hneg2 : ∀ w, -(∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q,
          ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) =
        (-1 : ℂ) * ∑ i, ∑ c, ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w :=
      fun w => by ring
    have hneg3 : ∀ w, -(∑ c : FormIdx n p q, ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w) =
        (-1 : ℂ) * ∑ c, ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w := fun w => by ring
    have hsub_eq : (fun w => (χtd w : ℂ) * D_fun a' w -
          (∑ i, ∑ c, ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) -
          (∑ c, ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w)) =
        fun w => ((χtd w : ℂ) * D_fun a' w +
          (-1 : ℂ) * ∑ i, ∑ c, ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) +
          (-1 : ℂ) * ∑ c, ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w := by
      ext w; ring
    have h12' : SliceCCInfOnHalfSpace (fun w => (χtd w : ℂ) * D_fun a' w +
        (-1 : ℂ) * ∑ i, ∑ c, ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) :=
      sliceCCInf_add hx1_sl (sliceCCInf_const_mul (-1) h2s)
    rw [hsub_eq, tanBesselL2_add_halfSpace (r - 1) δ m hδ (by linarith) h12' (sliceCCInf_const_mul (-1) h3s) hy,
      tanBesselL2_add_halfSpace (r - 1) δ m hδ (by linarith) hx1_sl (sliceCCInf_const_mul (-1) h2s) hy,
      tanBesselL2_const_mul_halfSpace (r - 1) δ m hδ (by linarith) (-1) h2s hy,
      tanBesselL2_const_mul_halfSpace (r - 1) δ m hδ (by linarith) (-1) h3s hy,
      tanBesselL2_sum_halfSpace (r - 1) δ m hδ (by linarith) Finset.univ _
        (fun i _ => sliceCCInf_sum Finset.univ _ fun c _ => hx2_sl i c) hy,
      tanBesselL2_sum_halfSpace (r - 1) δ m hδ (by linarith) Finset.univ _ (fun c _ => hx3_sl c) hy]
    simp_rw [Finset.sum_congr rfl fun i _ =>
      tanBesselL2_sum_halfSpace (r - 1) δ m hδ (by linarith) Finset.univ _ (fun c _ => hx2_sl i c) hy]
    ring
  let term0 := TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * D_fun a' w)
  let term1 : C87.ChartSpace n → ℂ := fun y => -∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q,
    TangentialBesselOp.tanBesselL2 (r - 1) δ m
      (fun w => ((χtd w : ℂ) * DTan_deg i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) y
  let term2 : C87.ChartSpace n → ℂ := fun y => -∑ c : FormIdx n p q,
    TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w) y
  let pieces : Fin 3 → C87.ChartSpace n → ℂ := fun j => match j with
    | 0 => term0
    | 1 => term1
    | 2 => term2
  have hpieces_mem : ∀ j : Fin 3, MemLp (pieces j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun j => by
    fin_cases j
    · exact (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ (memLp_mul_bounded hχC_cd hχC_cs (hD a').2)).1
    · exact (memLp_sum Finset.univ _ fun i _ => memLp_sum Finset.univ _ fun c _ =>
        (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ
          (memLp_mul_bounded (hχC_cd.mul (hDT_cd i a' c)) (hDT_cs i a' c).mul_left (hvtan_mem i c))).1).neg
    · exact (memLp_sum Finset.univ _ fun c _ =>
        (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ
          (memLp_mul_bounded (hχC_cd.mul (hDZ_cd a' c)) (hDZ_cs a' c).mul_left (hGW_mem c))).1).neg
  rw [normSqH_congr_halfSpace (g := fun y => ∑ j : Fin 3, pieces j y) fun y hy => by
    rw [h_eq y hy]; simp only [pieces, Fin.sum_univ_three, term0, term1, term2]]
  refine (normSqH_sum_le pieces hpieces_mem).trans ?_
  simp only [Fin.sum_univ_three, Fintype.card_fin, Nat.cast_ofNat, pieces]
  have hb0 : normSqH term0 ≤ Cχ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D_fun a')) :=
    (toReal_tanBesselL2_halfSpace_mono_le hr1_le_rp m hrp_le hδ hx1_sl
      (memLp_mul_bounded hχC_cd hχC_cs (hD a').2)).trans (hCχ hδ (hD a').1 (hD a').2)
  let t1_idx : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx =>
    TangentialBesselOp.tanBesselL2 (r - 1) δ m
      (fun w => ((χtd w : ℂ) * DTan_deg p_idx.1 w a' p_idx.2) *
        BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2) w)
  have hb1 : normSqH term1 ≤ Ntan * Nq * M_tot *
      ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    have h_term1 : term1 = fun y => -∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, t1_idx p_idx y :=
      funext fun y => by
        dsimp only [term1]
        congr 1
        exact (Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => t1_idx p_idx y)).symm
    have hneg_eq : normSqH term1 = normSqH (fun y => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, t1_idx p_idx y) := by
      rw [h_term1]; unfold normSqH; simp_rw [enorm_neg]
    rw [hneg_eq]
    have hmem_p : ∀ p_idx : Fin (2 * n - 1) × FormIdx n p q, MemLp (t1_idx p_idx) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun p_idx =>
      (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ
        (memLp_mul_bounded (hχC_cd.mul (hDT_cd p_idx.1 a' p_idx.2)) (hDT_cs p_idx.1 a' p_idx.2).mul_left
          (hvtan_mem p_idx.1 p_idx.2))).1
    have hsum1 := normSqH_sum_le t1_idx hmem_p
    have hcard_mul : (Fintype.card (Fin (2 * n - 1) × FormIdx n p q) : ℝ) = Ntan * Nq := by
      simp [Fintype.card_prod, Ntan, Nq]
    rw [hcard_mul] at hsum1
    rw [mul_assoc (Ntan * Nq) M_tot]
    refine hsum1.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hsum_le : ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, normSqH (t1_idx p_idx) ≤
        ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, M (a', p_idx.1, p_idx.2) *
          ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
      refine Finset.sum_le_sum fun p_idx _ => ?_
      refine ((hM (a', p_idx.1, p_idx.2) hδ (hGW p_idx.2).1 (hGW p_idx.2).2).trans
        (mul_le_mul_of_nonneg_left
          (toReal_tanBesselL2_halfSpace_mono_le hr_le m hre_le hδ (hGW_sl p_idx.2) (hGW_mem p_idx.2))
          (hM0 _))).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun c => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
          (fun _ _ => normSqH_nonneg _) (Finset.mem_univ p_idx.2)) (hM0 _)
    rw [← Finset.sum_mul] at hsum_le
    refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _))
    calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, M (a', p_idx.1, p_idx.2)
        ≤ ∑ i_d : Ideg, ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, M (i_d, p_idx.1, p_idx.2) :=
          Finset.single_le_sum (f := fun i_d => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, M (i_d, p_idx.1, p_idx.2))
            (fun _ _ => Finset.sum_nonneg fun _ _ => hM0 _) (Finset.mem_univ a')
      _ = M_tot := by simp [M_tot, Fintype.sum_prod_type]
  let t2_idx : FormIdx n p q → C87.ChartSpace n → ℂ := fun c =>
    TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => ((χtd w : ℂ) * DZero_deg w a' c) * G_W c w)
  have hb2 : normSqH term2 ≤ Nq * Z_tot *
      ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    have hneg_eq : normSqH term2 = normSqH (fun y => ∑ c : FormIdx n p q, t2_idx c y) := by
      unfold normSqH term2 t2_idx; simp_rw [enorm_neg]
    rw [hneg_eq]
    have hmem_z : ∀ c : FormIdx n p q, MemLp (t2_idx c) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
      (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ
        (memLp_mul_bounded (hχC_cd.mul (hDZ_cd a' c)) (hDZ_cs a' c).mul_left (hGW_mem c))).1
    have hsum2 := normSqH_sum_le t2_idx hmem_z
    refine hsum2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hsum_le : ∑ c : FormIdx n p q, normSqH (t2_idx c) ≤
        ∑ c : FormIdx n p q, Z (a', c) *
          ∑ d : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W d)) := by
      refine Finset.sum_le_sum fun c _ => ?_
      refine ((hZ (a', c) hδ (hGW_sl c) (hGW_mem c)).trans
        (mul_le_mul_of_nonneg_left
          (toReal_tanBesselL2_halfSpace_mono_le hr1_le_rpe m hre_le hδ (hGW_sl c) (hGW_mem c)) (hZ0 _))).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun d => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W d)))
          (fun _ _ => normSqH_nonneg _) (Finset.mem_univ c)) (hZ0 _)
    rw [← Finset.sum_mul] at hsum_le
    refine hsum_le.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _))
    calc ∑ c : FormIdx n p q, Z (a', c)
        ≤ ∑ i_d : Ideg, ∑ c : FormIdx n p q, Z (i_d, c) :=
          Finset.single_le_sum (f := fun i_d => ∑ c : FormIdx n p q, Z (i_d, c))
            (fun _ _ => Finset.sum_nonneg fun _ _ => hZ0 _) (Finset.mem_univ a')
      _ = Z_tot := by simp [Z_tot, Fintype.sum_prod_type]
  have hmax1 : Cχ ≤ max Cχ (Ntan * Nq * M_tot + Nq * Z_tot) := le_max_left _ _
  have hmax2 : Ntan * Nq * M_tot + Nq * Z_tot ≤ max Cχ (Ntan * Nq * M_tot + Nq * Z_tot) := le_max_right _ _
  have hA := normSqH_nonneg (TangentialBesselOp.tanBesselL2 r_prev δ m (D_fun a'))
  have hB : 0 ≤ ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
    Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  nlinarith

private lemma evalFirstOrderOp_comm_normal_mul_L2_le {n p q : ℕ} (S : C83.W9.Setting n)
    (hq1 : 1 ≤ q) (r_prev r ε : ℝ) (m : ℕ) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (_hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    (χtd : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (atd atd_inv : C87.ChartSpace n → ℂ)
    (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    (hatdi_cd : ContDiff ℝ ∞ atd_inv) (hatdi_cs : HasCompactSupport atd_inv)
    (hatd_inv_eq : ∀ y : C87.ChartSpace n, (χtd y : ℂ) * (atd y * atd_inv y) = (χtd y : ℂ))
    {Ba' Cai : ℝ} (hBa0 : 0 ≤ Ba') (hBa_le : ∀ y, ‖atd y‖ ≤ Ba')
    (hCai0 : 0 ≤ Cai)
    (hCai : ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        normSqH (fun y => atd_inv y * T_tan r δ m χtd f y - T_tan r δ m χtd (fun w => atd_inv w * f w) y) ≤
          Cai * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)))
    (data : BoundaryCoords.ChartDiffData n p q)
    (hS : 1 ≤ q → data.S1.conjTranspose * data.S1 + data.S2.conjTranspose * data.S2 = 1)
    (D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (hD1T_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => D1Tantd i y a b))
    (hD1T_cs : ∀ i a b, HasCompactSupport (fun y => D1Tantd i y a b))
    (hD1Z_cd : ∀ a b, ContDiff ℝ ∞ (fun y => D1Zerotd y a b))
    (hD1Z_cs : ∀ a b, HasCompactSupport (fun y => D1Zerotd y a b))
    (D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (hD2T_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => D2Tantd i y a b))
    (hD2T_cs : ∀ i a b, HasCompactSupport (fun y => D2Tantd i y a b))
    (hD2Z_cd : ∀ a b, ContDiff ℝ ∞ (fun y => D2Zerotd y a b))
    (hD2Z_cs : ∀ a b, HasCompactSupport (fun y => D2Zerotd y a b))
    {Cr1 Cr2 : ℝ} (hCr10 : 0 ≤ Cr1) (hCr20 : 0 ≤ Cr2)
    (hCr1 : ∀ {δ : ℝ}, 0 < δ →
      ∀ (G_W : FormIdx n p q → C87.ChartSpace n → ℂ) (D_fun : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ),
        (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
        (∀ a', SliceCCInfOnHalfSpace (D_fun a') ∧ MemLp (D_fun a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
        ∀ a', normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * D_fun a' w -
            (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, ((χtd w : ℂ) * D1Tantd i w a' b) * BoundaryCoords.chartTanDeriv i (G_W b) w) -
            (∑ b : FormIdx n p q, ((χtd w : ℂ) * D1Zerotd w a' b) * G_W b w))) ≤
          Cr1 * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D_fun a')) +
                 ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))))
    (hCr2 : ∀ {δ : ℝ}, 0 < δ →
      ∀ (G_W : FormIdx n p q → C87.ChartSpace n → ℂ) (D_fun : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ),
        (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
        (∀ a'', SliceCCInfOnHalfSpace (D_fun a'') ∧ MemLp (D_fun a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
        ∀ a'', normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * D_fun a'' w -
            (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, ((χtd w : ℂ) * D2Tantd i w a'' b) * BoundaryCoords.chartTanDeriv i (G_W b) w) -
            (∑ b : FormIdx n p q, ((χtd w : ℂ) * D2Zerotd w a'' b) * G_W b w))) ≤
          Cr2 * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D_fun a'')) +
                 ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))))
    {δ : ℝ} (hδ : 0 < δ)
    (G_W : FormIdx n p q → C87.ChartSpace n → ℂ)
    (D1_fun : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
    (D2_fun : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
    (hGW : ∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b))
    (hD1 : ∀ a', SliceCCInfOnHalfSpace (D1_fun a') ∧
      MemLp (D1_fun a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
      ∀ y, y.2 < 0 → y ∈ tsupport χtd → D1_fun a' y = evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_W a' y)
    (hD2 : ∀ a'', SliceCCInfOnHalfSpace (D2_fun a'') ∧
      MemLp (D2_fun a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
      ∀ y, y.2 < 0 → y ∈ tsupport χtd → D2_fun a'' y = evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'' y)
    (b : FormIdx n p q) :
    normSqH (fun y => atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_W b)) y -
        T_tan r δ m χtd (fun w => atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) y) ≤
      (2 * Ba' ^ 2 * Cai * (2 * (Fintype.card (FormIdx n p (q + 1)) : ℝ) *
          (∑ b₀ : FormIdx n p q, ∑ a' : FormIdx n p (q + 1), ‖data.S1.conjTranspose b₀ a'‖ ^ 2) * Cr1 +
        2 * (Fintype.card (FormIdx n p (q - 1)) : ℝ) *
          (∑ b₀ : FormIdx n p q, ∑ a'' : FormIdx n p (q - 1), ‖data.S2.conjTranspose b₀ a''‖ ^ 2) * Cr2)) *
        (∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) +
         ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun a')) +
         ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun a''))) := by
  have hm : r ≤ (2 * m : ℝ) := (show r ≤ r_prev + ε by linarith).trans hre_le
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hGW_sl : ∀ c, SliceCCInfOnHalfSpace (G_W c) := fun c => sliceCCInf_of_contDiff_hasCompactSupport (hGW c).1 (hGW c).2
  have hGW_mem : ∀ c, MemLp (G_W c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
    ((hGW c).1.continuous.memLp_of_hasCompactSupport (hGW c).2 : MemLp _ 2 volume).restrict _
  have hvt_cd : ContDiff ℝ ∞ (BoundaryCoords.chartNormDeriv S.hn (G_W b)) := by
    unfold BoundaryCoords.chartNormDeriv C87.partialChart
    exact ((hGW b).1.fderiv_right (by simp)).clm_apply contDiff_const
  have hvt_cs : HasCompactSupport (BoundaryCoords.chartNormDeriv S.hn (G_W b)) := by
    refine HasCompactSupport.of_support_subset_isCompact (hGW b).2.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G_W b =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (G_W b))ᶜ, (isClosed_tsupport (G_W b)).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [BoundaryCoords.chartNormDeriv, C87.partialChart, hev0.fderiv_eq])
  have hvt_sl : SliceCCInfOnHalfSpace (BoundaryCoords.chartNormDeriv S.hn (G_W b)) :=
    sliceCCInf_of_contDiff_hasCompactSupport hvt_cd hvt_cs
  have hvt_mem : MemLp (BoundaryCoords.chartNormDeriv S.hn (G_W b)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    ((hvt_cd.continuous.memLp_of_hasCompactSupport hvt_cs) : MemLp _ 2 volume).restrict _
  have hvtan_cd : ∀ i c, ContDiff ℝ ∞ (BoundaryCoords.chartTanDeriv i (G_W c)) := fun i c => by
    unfold BoundaryCoords.chartTanDeriv C87.partialChart
    exact ((hGW c).1.fderiv_right (by simp)).clm_apply contDiff_const
  have hvtan_cs : ∀ i c, HasCompactSupport (BoundaryCoords.chartTanDeriv i (G_W c)) := fun i c => by
    refine HasCompactSupport.of_support_subset_isCompact (hGW c).2.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G_W c =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (G_W c))ᶜ, (isClosed_tsupport (G_W c)).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [BoundaryCoords.chartTanDeriv, C87.partialChart, hev0.fderiv_eq])
  have hvtan_sl : ∀ i c, SliceCCInfOnHalfSpace (BoundaryCoords.chartTanDeriv i (G_W c)) := fun i c =>
    sliceCCInf_of_contDiff_hasCompactSupport (hvtan_cd i c) (hvtan_cs i c)
  have hvtan_mem : ∀ i c, MemLp (BoundaryCoords.chartTanDeriv i (G_W c)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun i c => ((hvtan_cd i c).continuous.memLp_of_hasCompactSupport (hvtan_cs i c) : MemLp _ 2 volume).restrict _
  let Rtot : ℝ := ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) +
    ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun a')) +
    ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun a''))
  have hR_nonneg : 0 ≤ Rtot := add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
    (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)) (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
  let Nq1 : ℝ := (Fintype.card (FormIdx n p (q + 1)) : ℝ)
  let Nqm : ℝ := (Fintype.card (FormIdx n p (q - 1)) : ℝ)
  let S1m : ℝ := ∑ b₀ : FormIdx n p q, ∑ a' : FormIdx n p (q + 1), ‖data.S1.conjTranspose b₀ a'‖ ^ 2
  let S2m : ℝ := ∑ b₀ : FormIdx n p q, ∑ a'' : FormIdx n p (q - 1), ‖data.S2.conjTranspose b₀ a''‖ ^ 2
  let f_t : C87.ChartSpace n → ℂ := fun w => atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w
  have hf_t_sl : SliceCCInfOnHalfSpace f_t := sliceCCInf_mul_contDiff hatd_cd hvt_sl
  have hf_t_mem : MemLp f_t 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := memLp_mul_bounded hatd_cd hatd_cs hvt_mem
  have h_eq_ai : ∀ y : C87.ChartSpace n, y.2 < 0 →
      atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_W b)) y - T_tan r δ m χtd f_t y =
      -atd y * (atd_inv y * T_tan r δ m χtd f_t y - T_tan r δ m χtd (fun w => atd_inv w * f_t w) y) := fun y hy => by
    dsimp only [T_tan]
    have hsub_eq : (fun w => (χtd w : ℂ) * (atd_inv w * f_t w)) =
        fun w => (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_W b) w := by
      ext w; dsimp only [f_t]
      calc (χtd w : ℂ) * (atd_inv w * (atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w))
          = ((χtd w : ℂ) * (atd w * atd_inv w)) * BoundaryCoords.chartNormDeriv S.hn (G_W b) w := by ring
        _ = (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_W b) w := by rw [hatd_inv_eq w]
    rw [hsub_eq]
    calc atd y * ((χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m _ y) -
          (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m _ y
        = atd y * ((χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m _ y) -
          ((χtd y : ℂ) * (atd y * atd_inv y)) * TangentialBesselOp.tanBesselL2 r δ m _ y := by rw [hatd_inv_eq y]
      _ = _ := by ring
  let g₁ : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ := fun a' w =>
    (χtd w : ℂ) * D1_fun a' w -
      (∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, ((χtd w : ℂ) * D1Tantd i w a' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) -
      (∑ c : FormIdx n p q, ((χtd w : ℂ) * D1Zerotd w a' c) * G_W c w)
  let g₂ : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ := fun a'' w =>
    (χtd w : ℂ) * D2_fun a'' w -
      (∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, ((χtd w : ℂ) * D2Tantd i w a'' c) * BoundaryCoords.chartTanDeriv i (G_W c) w) -
      (∑ c : FormIdx n p q, ((χtd w : ℂ) * D2Zerotd w a'' c) * G_W c w)
  have hχft_eq : ∀ w : C87.ChartSpace n, w.2 < 0 → (χtd w : ℂ) * f_t w =
      (∑ a' : FormIdx n p (q + 1), data.S1.conjTranspose b a' * g₁ a' w) +
      (∑ a'' : FormIdx n p (q - 1), data.S2.conjTranspose b a'' * g₂ a'' w) := fun w hw => by
    by_cases hw_ts : w ∈ tsupport χtd
    · have hd1 : ∀ a', D1_fun a' w = evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_W a' w :=
        fun a' => (hD1 a').2.2 w hw hw_ts
      have hd2 : ∀ a'', D2_fun a'' w = evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'' w :=
        fun a'' => (hD2 a'').2.2 w hw hw_ts
      have hrec := evalFirstOrderOp_recover_normal S hq1 atd data hS D1Tantd D1Zerotd D2Tantd D2Zerotd G_W b w
      dsimp only [f_t, g₁, g₂]
      rw [hrec]
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun a' _ => ?_
        have hsub3 : ∀ x A B C : ℂ, x * (A - B - C) = x * A - x * B - x * C := fun _ _ _ _ => by ring
        rw [← hd1 a', hsub3 (data.S1.conjTranspose b a'), hsub3 (χtd w : ℂ)]
        have ht : (χtd w : ℂ) * (data.S1.conjTranspose b a' * ∑ i : Fin (2 * n - 1), ∑ x : FormIdx n p q,
              D1Tantd i w a' x * BoundaryCoords.chartTanDeriv i (G_W x) w) =
            data.S1.conjTranspose b a' * ∑ x : Fin (2 * n - 1), ∑ x_1 : FormIdx n p q,
              (χtd w : ℂ) * D1Tantd x w a' x_1 * BoundaryCoords.chartTanDeriv x (G_W x_1) w := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
        have hz : (χtd w : ℂ) * (data.S1.conjTranspose b a' * ∑ x : FormIdx n p q,
              D1Zerotd w a' x * G_W x w) =
            data.S1.conjTranspose b a' * ∑ x : FormIdx n p q,
              (χtd w : ℂ) * D1Zerotd w a' x * G_W x w := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_; ring
        rw [ht, hz]; ring
      · refine Finset.sum_congr rfl fun a'' _ => ?_
        have hsub3 : ∀ x A B C : ℂ, x * (A - B - C) = x * A - x * B - x * C := fun _ _ _ _ => by ring
        rw [← hd2 a'', hsub3 (data.S2.conjTranspose b a''), hsub3 (χtd w : ℂ)]
        have ht : (χtd w : ℂ) * (data.S2.conjTranspose b a'' * ∑ i : Fin (2 * n - 1), ∑ x : FormIdx n p q,
              D2Tantd i w a'' x * BoundaryCoords.chartTanDeriv i (G_W x) w) =
            data.S2.conjTranspose b a'' * ∑ x : Fin (2 * n - 1), ∑ x_1 : FormIdx n p q,
              (χtd w : ℂ) * D2Tantd x w a'' x_1 * BoundaryCoords.chartTanDeriv x (G_W x_1) w := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
        have hz : (χtd w : ℂ) * (data.S2.conjTranspose b a'' * ∑ x : FormIdx n p q,
              D2Zerotd w a'' x * G_W x w) =
            data.S2.conjTranspose b a'' * ∑ x : FormIdx n p q,
              (χtd w : ℂ) * D2Zerotd w a'' x * G_W x w := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => ?_; ring
        rw [ht, hz]; ring
    · have hχ0 : χtd w = 0 := image_eq_zero_of_notMem_tsupport hw_ts
      simp [f_t, g₁, g₂, hχ0]
  have hg1_sl : ∀ a', SliceCCInfOnHalfSpace (g₁ a') := fun a' =>
    sliceCCInf_sub
      (sliceCCInf_sub (sliceCCInf_mul_contDiff hχC_cd (hD1 a').1)
        (sliceCCInf_sum Finset.univ _ fun i _ => sliceCCInf_sum Finset.univ _ fun c _ =>
          sliceCCInf_mul_contDiff (hχC_cd.mul (hD1T_cd i a' c)) (hvtan_sl i c)))
      (sliceCCInf_sum Finset.univ _ fun c _ => sliceCCInf_mul_contDiff (hχC_cd.mul (hD1Z_cd a' c)) (hGW_sl c))
  have hg2_sl : ∀ a'', SliceCCInfOnHalfSpace (g₂ a'') := fun a'' =>
    sliceCCInf_sub
      (sliceCCInf_sub (sliceCCInf_mul_contDiff hχC_cd (hD2 a'').1)
        (sliceCCInf_sum Finset.univ _ fun i _ => sliceCCInf_sum Finset.univ _ fun c _ =>
          sliceCCInf_mul_contDiff (hχC_cd.mul (hD2T_cd i a'' c)) (hvtan_sl i c)))
      (sliceCCInf_sum Finset.univ _ fun c _ => sliceCCInf_mul_contDiff (hχC_cd.mul (hD2Z_cd a'' c)) (hGW_sl c))
  have hg1_mem : ∀ a', MemLp (g₁ a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a' =>
    ((memLp_mul_bounded hχC_cd hχC_cs (hD1 a').2.1).sub
      (memLp_sum Finset.univ _ fun i _ => memLp_sum Finset.univ _ fun c _ =>
        memLp_mul_bounded (hχC_cd.mul (hD1T_cd i a' c)) (hD1T_cs i a' c).mul_left (hvtan_mem i c))).sub
      (memLp_sum Finset.univ _ fun c _ =>
        memLp_mul_bounded (hχC_cd.mul (hD1Z_cd a' c)) (hD1Z_cs a' c).mul_left (hGW_mem c))
  have hg2_mem : ∀ a'', MemLp (g₂ a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a'' =>
    ((memLp_mul_bounded hχC_cd hχC_cs (hD2 a'').2.1).sub
      (memLp_sum Finset.univ _ fun i _ => memLp_sum Finset.univ _ fun c _ =>
        memLp_mul_bounded (hχC_cd.mul (hD2T_cd i a'' c)) (hD2T_cs i a'' c).mul_left (hvtan_mem i c))).sub
      (memLp_sum Finset.univ _ fun c _ =>
        memLp_mul_bounded (hχC_cd.mul (hD2Z_cd a'' c)) (hD2Z_cs a'' c).mul_left (hGW_mem c))
  have hsplit_eq : ∀ y : C87.ChartSpace n, y.2 < 0 →
      TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f_t w) y =
        (∑ a' : FormIdx n p (q + 1), data.S1.conjTranspose b a' * TangentialBesselOp.tanBesselL2 (r - 1) δ m (g₁ a') y) +
        (∑ a'' : FormIdx n p (q - 1), data.S2.conjTranspose b a'' * TangentialBesselOp.tanBesselL2 (r - 1) δ m (g₂ a'') y) := fun y hy => by
    have hsl_sum1 := sliceCCInf_sum Finset.univ _ fun a' _ => sliceCCInf_const_mul (data.S1.conjTranspose b a') (hg1_sl a')
    have hsl_sum2 := sliceCCInf_sum Finset.univ _ fun a'' _ => sliceCCInf_const_mul (data.S2.conjTranspose b a'') (hg2_sl a'')
    have hsl_both : SliceCCInfOnHalfSpace (fun w => (∑ a', data.S1.conjTranspose b a' * g₁ a' w) + ∑ a'', data.S2.conjTranspose b a'' * g₂ a'' w) :=
      sliceCCInf_add hsl_sum1 hsl_sum2
    rw [tanBesselL2_eq_of_eqOn_halfSpace (r - 1) δ m hδ (by linarith) hsl_both hχft_eq hy,
      tanBesselL2_add_halfSpace (r - 1) δ m hδ (by linarith) hsl_sum1 hsl_sum2 hy,
      tanBesselL2_sum_halfSpace (r - 1) δ m hδ (by linarith) Finset.univ _
        (fun a' _ => sliceCCInf_const_mul (data.S1.conjTranspose b a') (hg1_sl a')) hy,
      tanBesselL2_sum_halfSpace (r - 1) δ m hδ (by linarith) Finset.univ _
        (fun a'' _ => sliceCCInf_const_mul (data.S2.conjTranspose b a'') (hg2_sl a'')) hy]
    congr 1
    · refine Finset.sum_congr rfl fun a' _ =>
        tanBesselL2_const_mul_halfSpace (r - 1) δ m hδ (by linarith) (data.S1.conjTranspose b a') (hg1_sl a') hy
    · refine Finset.sum_congr rfl fun a'' _ =>
        tanBesselL2_const_mul_halfSpace (r - 1) δ m hδ (by linarith) (data.S2.conjTranspose b a'') (hg2_sl a'') hy
  have hTg1_mem : ∀ a', MemLp (fun y => data.S1.conjTranspose b a' * TangentialBesselOp.tanBesselL2 (r - 1) δ m (g₁ a') y)
      2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a' =>
    (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ (hg1_mem a')).1.const_mul _
  have hTg2_mem : ∀ a'', MemLp (fun y => data.S2.conjTranspose b a'' * TangentialBesselOp.tanBesselL2 (r - 1) δ m (g₂ a'') y)
      2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a'' =>
    (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ (hg2_mem a'')).1.const_mul _
  have hs_rec : normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f_t w)) ≤
      (2 * Nq1 * S1m * Cr1 + 2 * Nqm * S2m * Cr2) * Rtot := by
    rw [normSqH_congr_halfSpace hsplit_eq]
    refine (normSqH_add_le (memLp_sum Finset.univ _ fun a' _ => hTg1_mem a')
      (memLp_sum Finset.univ _ fun a'' _ => hTg2_mem a'')).trans ?_
    have hb_sum1 : normSqH (fun y => ∑ a' : FormIdx n p (q + 1),
        data.S1.conjTranspose b a' * TangentialBesselOp.tanBesselL2 (r - 1) δ m (g₁ a') y) ≤
        Nq1 * S1m * Cr1 * Rtot := by
      refine (normSqH_sum_le _ hTg1_mem).trans ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hs_a : ∑ a' : FormIdx n p (q + 1),
          normSqH (fun y => data.S1.conjTranspose b a' * TangentialBesselOp.tanBesselL2 (r - 1) δ m (g₁ a') y) ≤
          ∑ a' : FormIdx n p (q + 1), ‖data.S1.conjTranspose b a'‖ ^ 2 * (Cr1 * Rtot) := by
        refine Finset.sum_le_sum fun a' _ => (normSqH_const_mul_le _ _
          (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ (hg1_mem a')).1).trans ?_
        refine mul_le_mul_of_nonneg_left ((hCr1 hδ G_W D1_fun hGW (fun x => ⟨(hD1 x).1, (hD1 x).2.1⟩) a').trans
          (mul_le_mul_of_nonneg_left ?_ hCr10)) (sq_nonneg _)
        have h1 : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun a')) ≤
            ∑ x, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun x)) :=
          Finset.single_le_sum (f := fun x => normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun x)))
            (fun _ _ => normSqH_nonneg _) (Finset.mem_univ a')
        linarith [Finset.sum_nonneg (s := Finset.univ) fun (x : FormIdx n p (q - 1)) _ =>
          normSqH_nonneg (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun x))]
      rw [← Finset.sum_mul] at hs_a
      refine hs_a.trans ?_
      have hS1_le : ∑ a' : FormIdx n p (q + 1), ‖data.S1.conjTranspose b a'‖ ^ 2 ≤ S1m :=
        Finset.single_le_sum (f := fun b₀ => ∑ a', ‖data.S1.conjTranspose b₀ a'‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      exact mul_le_mul_of_nonneg_right hS1_le (mul_nonneg hCr10 hR_nonneg)
    have hb_sum2 : normSqH (fun y => ∑ a'' : FormIdx n p (q - 1),
        data.S2.conjTranspose b a'' * TangentialBesselOp.tanBesselL2 (r - 1) δ m (g₂ a'') y) ≤
        Nqm * S2m * Cr2 * Rtot := by
      refine (normSqH_sum_le _ hTg2_mem).trans ?_
      rw [mul_assoc, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hs_a : ∑ a'' : FormIdx n p (q - 1),
          normSqH (fun y => data.S2.conjTranspose b a'' * TangentialBesselOp.tanBesselL2 (r - 1) δ m (g₂ a'') y) ≤
          ∑ a'' : FormIdx n p (q - 1), ‖data.S2.conjTranspose b a''‖ ^ 2 * (Cr2 * Rtot) := by
        refine Finset.sum_le_sum fun a'' _ => (normSqH_const_mul_le _ _
          (memLp_tanBesselL2_halfSpace (r - 1) m (by linarith) hδ (hg2_mem a'')).1).trans ?_
        refine mul_le_mul_of_nonneg_left ((hCr2 hδ G_W D2_fun hGW (fun x => ⟨(hD2 x).1, (hD2 x).2.1⟩) a'').trans
          (mul_le_mul_of_nonneg_left ?_ hCr20)) (sq_nonneg _)
        have h1 : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun a'')) ≤
            ∑ x, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun x)) :=
          Finset.single_le_sum (f := fun x => normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun x)))
            (fun _ _ => normSqH_nonneg _) (Finset.mem_univ a'')
        linarith [Finset.sum_nonneg (s := Finset.univ) fun (x : FormIdx n p (q + 1)) _ =>
          normSqH_nonneg (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun x))]
      rw [← Finset.sum_mul] at hs_a
      refine hs_a.trans ?_
      have hS2_le : ∑ a'' : FormIdx n p (q - 1), ‖data.S2.conjTranspose b a''‖ ^ 2 ≤ S2m :=
        Finset.single_le_sum (f := fun b₀ => ∑ a'', ‖data.S2.conjTranspose b₀ a''‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
      exact mul_le_mul_of_nonneg_right hS2_le (mul_nonneg hCr20 hR_nonneg)
    linarith [hb_sum1, hb_sum2]
  rw [normSqH_congr_halfSpace h_eq_ai]
  refine (normSqH_bdd_mul_le hBa0 (fun y => by rw [norm_neg]; exact hBa_le y)
    ((memLp_mul_bounded hatdi_cd hatdi_cs (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs hf_t_mem)).sub
      (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (memLp_mul_bounded hatdi_cd hatdi_cs hf_t_mem)))).trans ?_
  refine (mul_le_mul_of_nonneg_left (hCai hδ hf_t_sl hf_t_mem) (sq_nonneg _)).trans ?_
  have hS1m_nn : 0 ≤ S1m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS2m_nn : 0 ≤ S2m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h_nn : 0 ≤ Ba' ^ 2 * (Cai * ((2 * Nq1 * S1m * Cr1 + 2 * Nqm * S2m * Cr2) * Rtot)) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hCai0 (mul_nonneg
      (add_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hS1m_nn) hCr10)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hS2m_nn) hCr20))
      hR_nonneg))
  calc Ba' ^ 2 * (Cai * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f_t w)))
      ≤ Ba' ^ 2 * (Cai * ((2 * Nq1 * S1m * Cr1 + 2 * Nqm * S2m * Cr2) * Rtot)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs_rec hCai0) (sq_nonneg _)
    _ ≤ 2 * (Ba' ^ 2 * (Cai * ((2 * Nq1 * S1m * Cr1 + 2 * Nqm * S2m * Cr2) * Rtot))) :=
        le_mul_of_one_le_left h_nn (by norm_num)
    _ = _ := by dsimp only [Nq1, Nqm, S1m, S2m, Rtot]; ring

private lemma evalFirstOrderOp_comm_s1_L2_le {n p q : ℕ}
    {Iout : Type} [Fintype Iout]
    (S_mat : Matrix Iout (FormIdx n p q) ℂ)
    (atd : C87.ChartSpace n → ℂ) (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    {Ba' Cn : ℝ} (hBa0 : 0 ≤ Ba') (hBa_le : ∀ y, ‖atd y‖ ≤ Ba') (hCn0 : 0 ≤ Cn)
    {Rtot : ℝ} (err1 : FormIdx n p q → C87.ChartSpace n → ℂ)
    (herr1_mem : ∀ b : FormIdx n p q, MemLp (err1 b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (herr1_bnd : ∀ b : FormIdx n p q, normSqH (err1 b) ≤ Cn * Rtot)
    (hR0 : 0 ≤ Rtot) (a : Iout) :
    normSqH (fun y => ∑ b : FormIdx n p q, S_mat a b * (atd y * err1 b y)) ≤
      ((Fintype.card (FormIdx n p q) : ℝ) *
        ∑ a' : Iout, ∑ b : FormIdx n p q, ‖S_mat a' b‖ ^ 2 * Ba' ^ 2 * Cn) * Rtot := by
  have hsum_mem1 : ∀ b : FormIdx n p q, MemLp (fun y => S_mat a b * (atd y * err1 b y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b =>
    (memLp_mul_bounded hatd_cd hatd_cs (herr1_mem b)).const_mul _
  refine (normSqH_sum_le (fun b y => S_mat a b * (atd y * err1 b y)) hsum_mem1).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hb1_each : ∀ b : FormIdx n p q,
      normSqH (fun y => S_mat a b * (atd y * err1 b y)) ≤
        (‖S_mat a b‖ ^ 2 * Ba' ^ 2 * Cn) * Rtot := fun b => by
    have h1 := normSqH_const_mul_le (S_mat a b) (fun y => atd y * err1 b y)
      (memLp_mul_bounded hatd_cd hatd_cs (herr1_mem b))
    have h2 := normSqH_bdd_mul_le (ψ := atd) (f := err1 b) hBa0 hBa_le (herr1_mem b)
    have h2' : normSqH (fun y => atd y * err1 b y) ≤ Ba' ^ 2 * (Cn * Rtot) :=
      h2.trans (mul_le_mul_of_nonneg_left (herr1_bnd b) (sq_nonneg _))
    have h1' : normSqH (fun y => S_mat a b * (atd y * err1 b y)) ≤ ‖S_mat a b‖ ^ 2 * (Ba' ^ 2 * (Cn * Rtot)) :=
      h1.trans (mul_le_mul_of_nonneg_left h2' (sq_nonneg _))
    simpa only [mul_assoc] using h1'
  calc ∑ b : FormIdx n p q, normSqH (fun y => S_mat a b * (atd y * err1 b y))
      ≤ ∑ b : FormIdx n p q, (‖S_mat a b‖ ^ 2 * Ba' ^ 2 * Cn) * Rtot :=
        Finset.sum_le_sum fun b _ => hb1_each b
    _ = (∑ b : FormIdx n p q, ‖S_mat a b‖ ^ 2 * Ba' ^ 2 * Cn) * Rtot := (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ a' : Iout, ∑ b : FormIdx n p q, ‖S_mat a' b‖ ^ 2 * Ba' ^ 2 * Cn) * Rtot :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a' => ∑ b, ‖S_mat a' b‖ ^ 2 * Ba' ^ 2 * Cn)
          (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hCn0)
          (Finset.mem_univ a)) hR0

private lemma evalFirstOrderOp_comm_T_tan_L2_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (hq1 : 1 ≤ q) (r_prev r ε : ℝ) (m : ℕ) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (χtd : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (atd atd_inv : C87.ChartSpace n → ℂ)
    (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    (hatdi_cd : ContDiff ℝ ∞ atd_inv) (hatdi_cs : HasCompactSupport atd_inv)
    (hatd_inv_eq : ∀ y : C87.ChartSpace n, (χtd y : ℂ) * (atd y * atd_inv y) = (χtd y : ℂ))
    {Iout : Type} [Fintype Iout]
    (S_mat : Matrix Iout (FormIdx n p q) ℂ)
    (DTantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (DZerotd : C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (hDT_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => DTantd i y a b))
    (hDT_cs : ∀ i a b, HasCompactSupport (fun y => DTantd i y a b))
    (hDZ_cd : ∀ a b, ContDiff ℝ ∞ (fun y => DZerotd y a b))
    (hDZ_cs : ∀ a b, HasCompactSupport (fun y => DZerotd y a b))
    (data : BoundaryCoords.ChartDiffData n p q)
    (hS : 1 ≤ q → data.S1.conjTranspose * data.S1 + data.S2.conjTranspose * data.S2 = 1)
    (D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (hD1T_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => D1Tantd i y a b))
    (hD1T_cs : ∀ i a b, HasCompactSupport (fun y => D1Tantd i y a b))
    (hD1Z_cd : ∀ a b, ContDiff ℝ ∞ (fun y => D1Zerotd y a b))
    (hD1Z_cs : ∀ a b, HasCompactSupport (fun y => D1Zerotd y a b))
    (D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (hD2T_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => D2Tantd i y a b))
    (hD2T_cs : ∀ i a b, HasCompactSupport (fun y => D2Tantd i y a b))
    (hD2Z_cd : ∀ a b, ContDiff ℝ ∞ (fun y => D2Zerotd y a b))
    (hD2Z_cs : ∀ a b, HasCompactSupport (fun y => D2Zerotd y a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ (G_W : FormIdx n p q → C87.ChartSpace n → ℂ)
        (D1_fun : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
        (D2_fun : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ),
        (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
        (∀ a', SliceCCInfOnHalfSpace (D1_fun a') ∧
          MemLp (D1_fun a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
          ∀ y, y.2 < 0 → y ∈ tsupport χtd →
            D1_fun a' y = evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_W a' y) →
        (∀ a'', SliceCCInfOnHalfSpace (D2_fun a'') ∧
          MemLp (D2_fun a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
          ∀ y, y.2 < 0 → y ∈ tsupport χtd →
            D2_fun a'' y = evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'' y) →
        ∀ a : Iout,
          normSqH (fun y =>
              evalFirstOrderOp S.hn atd S_mat DTantd DZerotd (fun b => T_tan r δ m χtd (G_W b)) a y -
              T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_W a) y) ≤
            C * (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
                 ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun a')) +
                 ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun a''))) := by
  have hr_le : r ≤ r_prev + ε := by linarith
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  obtain ⟨Ba, hBa_le⟩ := hatd_cs.exists_bound_of_continuous hatd_cd.continuous
  let Ba' : ℝ := max Ba 0
  have hBT : ∀ i a b, ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖DTantd i y a b‖ ≤ B := fun i a b =>
    let ⟨B, hB⟩ := (hDT_cs i a b).exists_bound_of_continuous (hDT_cd i a b).continuous
    ⟨max B 0, le_max_right _ _, fun y => (hB y).trans (le_max_left _ _)⟩
  choose BT hBT0 hBT_le using hBT
  have hCn_ex : ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f G : C87.ChartSpace n → ℂ},
      ContDiff ℝ ∞ G → HasCompactSupport G → (∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y) →
        normSqH (fun y => BoundaryCoords.chartNormDeriv S.hn (T_tan r δ m χtd f) y -
            T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn G) y) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G) :=
    partialChart_T_tan_comm_L2_le r_prev r ε m hr_le hre_le χtd hχtd_cd hχtd_cs (C87.chartNormalIdx S.hn)
  obtain ⟨Cn, hCn0, hCn⟩ := hCn_ex
  have hCt_ex : ∀ i : Fin (2 * n - 1), ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f G : C87.ChartSpace n → ℂ},
      ContDiff ℝ ∞ G → HasCompactSupport G → (∀ y : C87.ChartSpace n, y.2 < 0 → f y = G y) →
        normSqH (fun y => BoundaryCoords.chartTanDeriv i (T_tan r δ m χtd f) y -
            T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i G) y) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G) :=
    fun i => partialChart_T_tan_comm_L2_le r_prev r ε m hr_le hre_le χtd hχtd_cd hχtd_cs
      ⟨i.1, by have := i.isLt; omega⟩
  choose Ct hCt0 hCt using hCt_ex
  obtain ⟨Cai, hCai0, hCai⟩ := mul_T_tan_comm_L2_le r m hm χtd hχtd_cd hχtd_cs atd_inv hatdi_cd hatdi_cs
  have hCDT_ex : ∀ i a b, ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        normSqH (fun y => DTantd i y a b * T_tan r δ m χtd f y -
            T_tan r δ m χtd (fun w => DTantd i w a b * f w) y) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)) :=
    fun i a b => mul_T_tan_comm_L2_le r m hm χtd hχtd_cd hχtd_cs (fun y => DTantd i y a b) (hDT_cd i a b) (hDT_cs i a b)
  choose CDT hCDT0 hCDT using hCDT_ex
  have hCDZ_ex : ∀ a b, ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {f : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        normSqH (fun y => DZerotd y a b * T_tan r δ m χtd f y -
            T_tan r δ m χtd (fun w => DZerotd w a b * f w) y) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * f w)) :=
    fun a b => mul_T_tan_comm_L2_le r m hm χtd hχtd_cd hχtd_cs (fun y => DZerotd y a b) (hDZ_cd a b) (hDZ_cs a b)
  choose CDZ hCDZ0 hCDZ using hCDZ_ex
  have hCTi_ex : ∀ i : Fin (2 * n - 1), ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ {G : C87.ChartSpace n → ℂ}, ContDiff ℝ ∞ G → HasCompactSupport G →
        normSqH (TangentialBesselOp.tanBesselL2 (r - 1) δ m (fun w => (χtd w : ℂ) * BoundaryCoords.chartTanDeriv i G w)) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 r δ m G) := fun i => by
    simpa only [sub_add_cancel] using
      toReal_tanBesselL2_halfSpace_chartTanDeriv_le hχC_cd hχC_cs i (r - 1) m (by linarith)
  choose CTi hCTi0 hCTi using hCTi_ex
  obtain ⟨Cχ_rpe, hCχ_rpe0, hCχ_rpe⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs (r_prev + ε) m hre_le
  obtain ⟨Cr1, hCr10, hCr1⟩ := recover_normal_piece_L2_le S r_prev r ε m hre_le hr_lo hr_hi hε0 hε1
    χtd hχtd_cd hχtd_cs D1Tantd D1Zerotd hD1T_cd hD1T_cs hD1Z_cd hD1Z_cs
  obtain ⟨Cr2, hCr20, hCr2⟩ := recover_normal_piece_L2_le S r_prev r ε m hre_le hr_lo hr_hi hε0 hε1
    χtd hχtd_cd hχtd_cs D2Tantd D2Zerotd hD2T_cd hD2T_cs hD2Z_cd hD2Z_cs
  let Nq : ℝ := (Fintype.card (FormIdx n p q) : ℝ)
  let Nq1 : ℝ := (Fintype.card (FormIdx n p (q + 1)) : ℝ)
  let Nqm : ℝ := (Fintype.card (FormIdx n p (q - 1)) : ℝ)
  let Ntan : ℝ := (Fintype.card (Fin (2 * n - 1)) : ℝ)
  let S1m : ℝ := ∑ b : FormIdx n p q, ∑ a' : FormIdx n p (q + 1), ‖data.S1.conjTranspose b a'‖ ^ 2
  let S2m : ℝ := ∑ b : FormIdx n p q, ∑ a'' : FormIdx n p (q - 1), ‖data.S2.conjTranspose b a''‖ ^ 2
  let C_rec_b : ℝ := 2 * Ba' ^ 2 * Cai * (2 * Nq1 * S1m * Cr1 + 2 * Nqm * S2m * Cr2)
  let C_tot : ℝ := 5 * (
    (Nq * ∑ a : Iout, ∑ b : FormIdx n p q, ‖S_mat a b‖ ^ 2 * Ba' ^ 2 * Cn) +
    (Nq * ∑ a : Iout, ∑ b : FormIdx n p q, ‖S_mat a b‖ ^ 2 * C_rec_b) +
    (Ntan * Nq * ∑ a : Iout, ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, BT i a b ^ 2 * Ct i) +
    (Ntan * Nq * ∑ a : Iout, ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, CDT i a b * CTi i) +
    (Nq * ∑ a : Iout, ∑ b : FormIdx n p q, CDZ a b * Cχ_rpe))
  have hCtot_nn : 0 ≤ C_tot := by
    have hS1m_nn : 0 ≤ S1m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hS2m_nn : 0 ≤ S2m := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCrec_nn : 0 ≤ C_rec_b :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hCai0)
        (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hS1m_nn) hCr10)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) hS2m_nn) hCr20))
    have h1 : 0 ≤ Nq * ∑ a : Iout, ∑ b : FormIdx n p q, ‖S_mat a b‖ ^ 2 * Ba' ^ 2 * Cn :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hCn0)
    have h2 : 0 ≤ Nq * ∑ a : Iout, ∑ b : FormIdx n p q, ‖S_mat a b‖ ^ 2 * C_rec_b :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) hCrec_nn)
    have h3 : 0 ≤ Ntan * Nq * ∑ a : Iout, ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, BT i a b ^ 2 * Ct i :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hCt0 i))
    have h4 : 0 ≤ Ntan * Nq * ∑ a : Iout, ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, CDT i a b * CTi i :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => mul_nonneg (hCDT0 i a b) (hCTi0 i))
    have h5 : 0 ≤ Nq * ∑ a : Iout, ∑ b : FormIdx n p q, CDZ a b * Cχ_rpe :=
      mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => mul_nonneg (hCDZ0 a b) hCχ_rpe0)
    exact mul_nonneg (by norm_num) (add_nonneg (add_nonneg (add_nonneg (add_nonneg h1 h2) h3) h4) h5)
  refine ⟨C_tot, hCtot_nn, fun {δ} hδ G_W D1_fun D2_fun hGW hD1 hD2 a => ?_⟩
  have hGW_sl : ∀ b, SliceCCInfOnHalfSpace (G_W b) := fun b =>
    sliceCCInf_of_contDiff_hasCompactSupport (hGW b).1 (hGW b).2
  have hGW_mem : ∀ b, MemLp (G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b =>
    ((hGW b).1.continuous.memLp_of_hasCompactSupport (hGW b).2 : MemLp _ 2 volume).restrict _
  have hvt_cd : ∀ b, ContDiff ℝ ∞ (BoundaryCoords.chartNormDeriv S.hn (G_W b)) := fun b => by
    unfold BoundaryCoords.chartNormDeriv C87.partialChart
    exact ((hGW b).1.fderiv_right (by simp)).clm_apply contDiff_const
  have hvt_cs : ∀ b, HasCompactSupport (BoundaryCoords.chartNormDeriv S.hn (G_W b)) := fun b => by
    refine HasCompactSupport.of_support_subset_isCompact (hGW b).2.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G_W b =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (G_W b))ᶜ, (isClosed_tsupport (G_W b)).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [BoundaryCoords.chartNormDeriv, C87.partialChart, hev0.fderiv_eq])
  have hvt_sl : ∀ b, SliceCCInfOnHalfSpace (BoundaryCoords.chartNormDeriv S.hn (G_W b)) := fun b =>
    sliceCCInf_of_contDiff_hasCompactSupport (hvt_cd b) (hvt_cs b)
  have hvt_mem : ∀ b, MemLp (BoundaryCoords.chartNormDeriv S.hn (G_W b)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b =>
    ((hvt_cd b).continuous.memLp_of_hasCompactSupport (hvt_cs b) : MemLp _ 2 volume).restrict _
  have hvtan_cd : ∀ i b, ContDiff ℝ ∞ (BoundaryCoords.chartTanDeriv i (G_W b)) := fun i b => by
    unfold BoundaryCoords.chartTanDeriv C87.partialChart
    exact ((hGW b).1.fderiv_right (by simp)).clm_apply contDiff_const
  have hvtan_cs : ∀ i b, HasCompactSupport (BoundaryCoords.chartTanDeriv i (G_W b)) := fun i b => by
    refine HasCompactSupport.of_support_subset_isCompact (hGW b).2.isCompact fun w hw => ?_
    by_contra hnot
    have hev0 : G_W b =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (G_W b))ᶜ, (isClosed_tsupport (G_W b)).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
    exact hw (by simp [BoundaryCoords.chartTanDeriv, C87.partialChart, hev0.fderiv_eq])
  have hvtan_sl : ∀ i b, SliceCCInfOnHalfSpace (BoundaryCoords.chartTanDeriv i (G_W b)) := fun i b =>
    sliceCCInf_of_contDiff_hasCompactSupport (hvtan_cd i b) (hvtan_cs i b)
  have hvtan_mem : ∀ i b, MemLp (BoundaryCoords.chartTanDeriv i (G_W b)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun i b =>
    ((hvtan_cd i b).continuous.memLp_of_hasCompactSupport (hvtan_cs i b) : MemLp _ 2 volume).restrict _
  let Rtot : ℝ := ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
    ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun a')) +
    ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun a''))
  have hR_nonneg : 0 ≤ Rtot := add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
    (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)) (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
  have hle_R_c : ∀ c : FormIdx n p q,
      normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) ≤ Rtot := fun c =>
    ((Finset.single_le_sum
        (f := fun d : FormIdx n p q => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W d)))
        (fun _ _ => normSqH_nonneg _) (Finset.mem_univ c)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun a' _ => normSqH_nonneg _))).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun a'' _ => normSqH_nonneg _))
  have hp1_mem : ∀ b : FormIdx n p q, MemLp (fun y => BoundaryCoords.chartNormDeriv S.hn (T_tan r δ m χtd (G_W b)) y -
      T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_W b)) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b => by
    let dχ := C87.partialChart (C87.chartNormalIdx S.hn) (fun z => (χtd z : ℂ))
    have hdχ_cd : ContDiff ℝ ∞ dχ := (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hdχ_cs : HasCompactSupport dχ := HasCompactSupport.of_support_subset_isCompact hχC_cs.isCompact fun w hw => by
      by_contra hnot
      have hev0 : (fun z => (χtd z : ℂ)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (fun z => (χtd z : ℂ)))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun z hz => image_eq_zero_of_notMem_tsupport (f := fun w => (χtd w : ℂ)) hz⟩
      exact hw (by simp [dχ, C87.partialChart, hev0.fderiv_eq])
    have hm1 := memLp_mul_bounded hdχ_cd hdχ_cs
      (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hχC_cd hχC_cs (hGW_mem b))).1
    have hm2 := memLp_mul_bounded hχC_cd hχC_cs
      (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hdχ_cd hdχ_cs (hGW_mem b))).1
    exact (hm1.add hm2).ae_eq (ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n) fun y hy =>
      (partialChart_T_tan_comm_eq r hδ m hm hχtd_cd hχtd_cs (hGW b).1 (hGW b).2 (fun _ _ => rfl)
        (C87.chartNormalIdx S.hn) hy).symm)
  have hpi_mem : ∀ i b, MemLp (fun y => BoundaryCoords.chartTanDeriv i (T_tan r δ m χtd (G_W b)) y -
      T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_W b)) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun i b => by
    let dχ := C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (fun z => (χtd z : ℂ))
    have hdχ_cd : ContDiff ℝ ∞ dχ := (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
    have hdχ_cs : HasCompactSupport dχ := HasCompactSupport.of_support_subset_isCompact hχC_cs.isCompact fun w hw => by
      by_contra hnot
      have hev0 : (fun z => (χtd z : ℂ)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (fun z => (χtd z : ℂ)))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun z hz => image_eq_zero_of_notMem_tsupport (f := fun w => (χtd w : ℂ)) hz⟩
      exact hw (by simp [dχ, C87.partialChart, hev0.fderiv_eq])
    have hm1 := memLp_mul_bounded hdχ_cd hdχ_cs
      (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hχC_cd hχC_cs (hGW_mem b))).1
    have hm2 := memLp_mul_bounded hχC_cd hχC_cs
      (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hdχ_cd hdχ_cs (hGW_mem b))).1
    exact (hm1.add hm2).ae_eq (ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n) fun y hy =>
      (partialChart_T_tan_comm_eq r hδ m hm hχtd_cd hχtd_cs (hGW b).1 (hGW b).2 (fun _ _ => rfl)
        ⟨i.1, by have := i.isLt; omega⟩ hy).symm)
  let s1 : C87.ChartSpace n → ℂ := fun y => ∑ b : FormIdx n p q, S_mat a b *
    (atd y * (BoundaryCoords.chartNormDeriv S.hn (T_tan r δ m χtd (G_W b)) y -
      T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_W b)) y))
  let s2 : C87.ChartSpace n → ℂ := fun y => ∑ b : FormIdx n p q, S_mat a b *
    (atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_W b)) y -
      T_tan r δ m χtd (fun w => atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) y)
  let s3 : C87.ChartSpace n → ℂ := fun y => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i y a b *
    (BoundaryCoords.chartTanDeriv i (T_tan r δ m χtd (G_W b)) y -
      T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_W b)) y)
  let s4 : C87.ChartSpace n → ℂ := fun y => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
    (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_W b)) y -
      T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_W b) w) y)
  let s5 : C87.ChartSpace n → ℂ := fun y => ∑ b : FormIdx n p q,
    (DZerotd y a b * T_tan r δ m χtd (G_W b) y -
      T_tan r δ m χtd (fun w => DZerotd w a b * G_W b w) y)
  have hs1_mem : MemLp s1 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun b _ => (memLp_mul_bounded hatd_cd hatd_cs (hp1_mem b)).const_mul _
  have hs2_mem : MemLp s2 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun b _ => ((memLp_mul_bounded hatd_cd hatd_cs
      (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (hvt_mem b))).sub
      (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (memLp_mul_bounded hatd_cd hatd_cs (hvt_mem b)))).const_mul _
  have hs3_mem : MemLp s3 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun i _ => memLp_sum Finset.univ _ fun b _ =>
      memLp_mul_bounded (hDT_cd i a b) (hDT_cs i a b) (hpi_mem i b)
  have hs4_mem : MemLp s4 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun i _ => memLp_sum Finset.univ _ fun b _ =>
      (memLp_mul_bounded (hDT_cd i a b) (hDT_cs i a b)
        (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (hvtan_mem i b))).sub
        (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (memLp_mul_bounded (hDT_cd i a b) (hDT_cs i a b) (hvtan_mem i b)))
  have hs5_mem : MemLp s5 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun b _ =>
      (memLp_mul_bounded (hDZ_cd a b) (hDZ_cs a b)
        (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (hGW_mem b))).sub
        (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (memLp_mul_bounded (hDZ_cd a b) (hDZ_cs a b) (hGW_mem b)))
  have hs_bnd1 : normSqH s1 ≤ (Nq * ∑ a' : Iout, ∑ b : FormIdx n p q, ‖S_mat a' b‖ ^ 2 * Ba' ^ 2 * Cn) * Rtot :=
    evalFirstOrderOp_comm_s1_L2_le S_mat atd hatd_cd hatd_cs
      (show 0 ≤ Ba' from le_max_right _ _) (fun y => (hBa_le y).trans (le_max_left _ _)) hCn0
      (Rtot := Rtot)
      (fun b y => BoundaryCoords.chartNormDeriv S.hn (T_tan r δ m χtd (G_W b)) y -
        T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_W b)) y)
      hp1_mem
      (fun b => (hCn hδ (f := G_W b) (G := G_W b) (hGW b).1 (hGW b).2 fun _ _ => rfl).trans
        (mul_le_mul_of_nonneg_left (hle_R_c b) hCn0))
      hR_nonneg a
  have hT2_comm : ∀ b : FormIdx n p q,
      normSqH (fun y => atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_W b)) y -
          T_tan r δ m χtd (fun w => atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) y) ≤
        C_rec_b * Rtot := fun b =>
    evalFirstOrderOp_comm_normal_mul_L2_le S hq1 r_prev r ε m hre_le hr_lo hr_hi hε0 hε1
      χtd hχtd_cd hχtd_cs atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs hatd_inv_eq
      (show 0 ≤ Ba' from le_max_right _ _) (fun y => (hBa_le y).trans (le_max_left _ _))
      hCai0 hCai data hS D1Tantd D1Zerotd hD1T_cd hD1T_cs hD1Z_cd hD1Z_cs
      D2Tantd D2Zerotd hD2T_cd hD2T_cs hD2Z_cd hD2Z_cs hCr10 hCr20
      (fun hδ' G D hG hD a' => hCr1 hδ' G D hG hD a')
      (fun hδ' G D hG hD a'' => hCr2 hδ' G D hG hD a'')
      hδ G_W D1_fun D2_fun hGW hD1 hD2 b
  have hs_bnd2 : normSqH s2 ≤ (Nq * ∑ a' : Iout, ∑ b : FormIdx n p q, ‖S_mat a' b‖ ^ 2 * C_rec_b) * Rtot := by
    refine (normSqH_sum_le _ fun b => ((memLp_mul_bounded hatd_cd hatd_cs
      (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (hvt_mem b))).sub
      (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (memLp_mul_bounded hatd_cd hatd_cs (hvt_mem b)))).const_mul _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hb2_sum : ∑ b : FormIdx n p q, normSqH (fun y => S_mat a b *
          (atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_W b)) y -
            T_tan r δ m χtd (fun w => atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) y)) ≤
        ∑ b : FormIdx n p q, (‖S_mat a b‖ ^ 2 * C_rec_b) * Rtot := by
      refine Finset.sum_le_sum fun b _ => (normSqH_const_mul_le _ _
        ((memLp_mul_bounded hatd_cd hatd_cs (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (hvt_mem b))).sub
          (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (memLp_mul_bounded hatd_cd hatd_cs (hvt_mem b))))).trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hT2_comm b) (sq_nonneg _)
    exact hb2_sum.trans (le_trans (Finset.sum_mul _ _ _).symm.le
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun a' => ∑ b, ‖S_mat a' b‖ ^ 2 * C_rec_b)
        (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ a)) hR_nonneg))
  let s3_idx : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx y =>
    DTantd p_idx.1 y a p_idx.2 * (BoundaryCoords.chartTanDeriv p_idx.1 (T_tan r δ m χtd (G_W p_idx.2)) y -
      T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2)) y)
  have hs_bnd3 : normSqH s3 ≤ (Ntan * Nq * ∑ a' : Iout, ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, BT i a' b ^ 2 * Ct i) * Rtot := by
    have hprod_eq : s3 = fun y => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, s3_idx p_idx y :=
      funext fun y => (Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => s3_idx p_idx y)).symm
    rw [hprod_eq]
    have hmem3 : ∀ p_idx : Fin (2 * n - 1) × FormIdx n p q, MemLp (s3_idx p_idx) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun p_idx =>
      memLp_mul_bounded (hDT_cd p_idx.1 a p_idx.2) (hDT_cs p_idx.1 a p_idx.2) (hpi_mem p_idx.1 p_idx.2)
    have hsum3 := normSqH_sum_le s3_idx hmem3
    have hcard3 : (Fintype.card (Fin (2 * n - 1) × FormIdx n p q) : ℝ) = Ntan * Nq := by
      rw [Fintype.card_prod, Nat.cast_mul]
    rw [hcard3] at hsum3
    rw [mul_assoc (Ntan * Nq)]
    refine hsum3.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hb3_sum : ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, normSqH (fun y => DTantd p_idx.1 y a p_idx.2 *
          (BoundaryCoords.chartTanDeriv p_idx.1 (T_tan r δ m χtd (G_W p_idx.2)) y -
            T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2)) y)) ≤
        ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (BT p_idx.1 a p_idx.2 ^ 2 * Ct p_idx.1) * Rtot := by
      refine Finset.sum_le_sum fun p_idx _ => ?_
      refine (normSqH_bdd_mul_le (hBT0 p_idx.1 a p_idx.2) (hBT_le p_idx.1 a p_idx.2)
        (hpi_mem p_idx.1 p_idx.2)).trans ?_
      have hb := hCt p_idx.1 hδ (f := G_W p_idx.2) (G := G_W p_idx.2) (hGW p_idx.2).1 (hGW p_idx.2).2 fun _ _ => rfl
      have hle_R : normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2)) ≤ Rtot :=
        hle_R_c p_idx.2
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hle_R (hCt0 p_idx.1))) (sq_nonneg _)
    calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, normSqH (fun y => DTantd p_idx.1 y a p_idx.2 *
            (BoundaryCoords.chartTanDeriv p_idx.1 (T_tan r δ m χtd (G_W p_idx.2)) y -
              T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2)) y))
        ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (BT p_idx.1 a p_idx.2 ^ 2 * Ct p_idx.1) * Rtot := hb3_sum
      _ = (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, BT i a b ^ 2 * Ct i) * Rtot := by
          rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ ≤ (∑ a' : Iout, ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, BT i a' b ^ 2 * Ct i) * Rtot :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun a' => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, BT i a' b ^ 2 * Ct i)
            (fun _ _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (hCt0 i))
            (Finset.mem_univ a)) hR_nonneg
  let s4_idx : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx y =>
    DTantd p_idx.1 y a p_idx.2 * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2)) y -
      T_tan r δ m χtd (fun w => DTantd p_idx.1 w a p_idx.2 * BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2) w) y
  have hs_bnd4 : normSqH s4 ≤ (Ntan * Nq * ∑ a' : Iout, ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, CDT i a' b * CTi i) * Rtot := by
    have hprod_eq : s4 = fun y => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, s4_idx p_idx y :=
      funext fun y => (Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => s4_idx p_idx y)).symm
    rw [hprod_eq]
    have hmem4 : ∀ p_idx : Fin (2 * n - 1) × FormIdx n p q, MemLp (s4_idx p_idx) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun p_idx =>
      (memLp_mul_bounded (hDT_cd p_idx.1 a p_idx.2) (hDT_cs p_idx.1 a p_idx.2)
        (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (hvtan_mem p_idx.1 p_idx.2))).sub
        (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (memLp_mul_bounded (hDT_cd p_idx.1 a p_idx.2) (hDT_cs p_idx.1 a p_idx.2)
          (hvtan_mem p_idx.1 p_idx.2)))
    have hsum4 := normSqH_sum_le s4_idx hmem4
    have hcard4 : (Fintype.card (Fin (2 * n - 1) × FormIdx n p q) : ℝ) = Ntan * Nq := by
      rw [Fintype.card_prod, Nat.cast_mul]
    rw [hcard4] at hsum4
    rw [mul_assoc (Ntan * Nq)]
    refine hsum4.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
    have hb4_sum : ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, normSqH (fun y =>
          DTantd p_idx.1 y a p_idx.2 * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2)) y -
            T_tan r δ m χtd (fun w => DTantd p_idx.1 w a p_idx.2 * BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2) w) y) ≤
        ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (CDT p_idx.1 a p_idx.2 * CTi p_idx.1) * Rtot := by
      refine Finset.sum_le_sum fun p_idx _ => ?_
      have h1 := hCDT p_idx.1 a p_idx.2 hδ (hvtan_sl p_idx.1 p_idx.2) (hvtan_mem p_idx.1 p_idx.2)
      have h2 := hCTi p_idx.1 hδ (hGW p_idx.2).1 (hGW p_idx.2).2
      have h3 := toReal_tanBesselL2_halfSpace_mono_le hr_le m hre_le hδ (hGW_sl p_idx.2) (hGW_mem p_idx.2)
      have hle_R : normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2)) ≤ Rtot :=
        hle_R_c p_idx.2
      calc normSqH (fun y => DTantd p_idx.1 y a p_idx.2 * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2)) y -
            T_tan r δ m χtd (fun w => DTantd p_idx.1 w a p_idx.2 * BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2) w) y)
          ≤ CDT p_idx.1 a p_idx.2 * (CTi p_idx.1 * normSqH (TangentialBesselOp.tanBesselL2 r δ m (G_W p_idx.2))) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (hCDT0 p_idx.1 a p_idx.2))
        _ ≤ (CDT p_idx.1 a p_idx.2 * CTi p_idx.1) * Rtot := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h3.trans hle_R) (hCTi0 p_idx.1))
              (hCDT0 p_idx.1 a p_idx.2)
    calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, normSqH (fun y =>
          DTantd p_idx.1 y a p_idx.2 * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2)) y -
            T_tan r δ m χtd (fun w => DTantd p_idx.1 w a p_idx.2 * BoundaryCoords.chartTanDeriv p_idx.1 (G_W p_idx.2) w) y)
        ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (CDT p_idx.1 a p_idx.2 * CTi p_idx.1) * Rtot := hb4_sum
      _ = (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, CDT i a b * CTi i) * Rtot := by
          rw [← Finset.sum_mul, Fintype.sum_prod_type]
      _ ≤ (∑ a' : Iout, ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, CDT i a' b * CTi i) * Rtot :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun a' => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, CDT i a' b * CTi i)
            (fun a' _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun b _ => mul_nonneg (hCDT0 i a' b) (hCTi0 i))
            (Finset.mem_univ a)) hR_nonneg
  have hs_bnd5 : normSqH s5 ≤ (Nq * ∑ a' : Iout, ∑ b : FormIdx n p q, CDZ a' b * Cχ_rpe) * Rtot := by
    refine (normSqH_sum_le _ fun b => (memLp_mul_bounded (hDZ_cd a b) (hDZ_cs a b)
      (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (hGW_mem b))).sub
      (memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (memLp_mul_bounded (hDZ_cd a b) (hDZ_cs a b) (hGW_mem b)))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hb5_sum : ∑ b : FormIdx n p q, normSqH (fun y =>
          DZerotd y a b * T_tan r δ m χtd (G_W b) y -
            T_tan r δ m χtd (fun w => DZerotd w a b * G_W b w) y) ≤
        ∑ b : FormIdx n p q, (CDZ a b * Cχ_rpe) * Rtot := by
      refine Finset.sum_le_sum fun b _ => ?_
      have h1 := hCDZ a b hδ (hGW_sl b) (hGW_mem b)
      have h2 := toReal_tanBesselL2_halfSpace_mono_le (show r - 1 ≤ r_prev + ε by linarith) m hre_le hδ
        (sliceCCInf_mul_contDiff hχC_cd (hGW_sl b)) (memLp_mul_bounded hχC_cd hχC_cs (hGW_mem b))
      have h3 := hCχ_rpe hδ (hGW_sl b) (hGW_mem b)
      have hle_R : normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) ≤ Rtot :=
        hle_R_c b
      calc normSqH (fun y => DZerotd y a b * T_tan r δ m χtd (G_W b) y -
            T_tan r δ m χtd (fun w => DZerotd w a b * G_W b w) y)
          ≤ CDZ a b * (Cχ_rpe * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (hCDZ0 a b))
        _ ≤ (CDZ a b * Cχ_rpe) * Rtot := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_R hCχ_rpe0) (hCDZ0 a b)
    calc ∑ b : FormIdx n p q, normSqH (fun y => DZerotd y a b * T_tan r δ m χtd (G_W b) y -
            T_tan r δ m χtd (fun w => DZerotd w a b * G_W b w) y)
        ≤ ∑ b : FormIdx n p q, (CDZ a b * Cχ_rpe) * Rtot := hb5_sum
      _ = (∑ b : FormIdx n p q, CDZ a b * Cχ_rpe) * Rtot := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ a' : Iout, ∑ b : FormIdx n p q, CDZ a' b * Cχ_rpe) * Rtot :=
          mul_le_mul_of_nonneg_right (Finset.single_le_sum
            (f := fun a' => ∑ b : FormIdx n p q, CDZ a' b * Cχ_rpe)
            (fun a' _ => Finset.sum_nonneg fun b _ => mul_nonneg (hCDZ0 a' b) hCχ_rpe0)
            (Finset.mem_univ a)) hR_nonneg
  let five : Fin 5 → C87.ChartSpace n → ℂ := fun j => match j with
    | 0 => s1 | 1 => s2 | 2 => s3 | 3 => s4 | 4 => s5
  have hfive_mem : ∀ j : Fin 5, MemLp (five j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun j =>
    match j with | 0 => hs1_mem | 1 => hs2_mem | 2 => hs3_mem | 3 => hs4_mem | 4 => hs5_mem
  have hfive_congr : normSqH (fun y => evalFirstOrderOp S.hn atd S_mat DTantd DZerotd (fun b => T_tan r δ m χtd (G_W b)) a y -
      T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_W a) y) = normSqH (fun y => ∑ j : Fin 5, five j y) := by
    refine normSqH_congr_halfSpace fun y hy => ?_
    have ht1 : ∀ b, SliceCCInfOnHalfSpace (fun w => S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) := fun b =>
      sliceCCInf_of_contDiff_hasCompactSupport ((contDiff_const.mul hatd_cd).mul (hvt_cd b)) (hatd_cs.mul_left.mul_right)
    have ht2 : ∀ i b, SliceCCInfOnHalfSpace (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_W b) w) := fun i b =>
      sliceCCInf_of_contDiff_hasCompactSupport ((hDT_cd i a b).mul (hvtan_cd i b)) (hDT_cs i a b).mul_right
    have ht3 : ∀ b, SliceCCInfOnHalfSpace (fun w => DZerotd w a b * G_W b w) := fun b =>
      sliceCCInf_of_contDiff_hasCompactSupport ((hDZ_cd a b).mul (hGW b).1) (hDZ_cs a b).mul_right
    have hS2_sl : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n - 1))),
        SliceCCInfOnHalfSpace (fun w => ∑ b : FormIdx n p q, DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_W b) w) :=
      fun i _ => sliceCCInf_sum _ _ fun b _ => ht2 i b
    have hf_eq : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_W a =
        fun w => (∑ b : FormIdx n p q, S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) +
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_W b) w) +
          (∑ b : FormIdx n p q, DZerotd w a b * G_W b w) := funext fun w => by
      unfold evalFirstOrderOp; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    have hB_lin :
        T_tan r δ m χtd (fun w => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_W b) w) y =
          ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_W b) w) y :=
      (T_tan_sum_halfSpace r δ m hδ hm χtd hχtd_cd Finset.univ _ hS2_sl hy).trans
        (Finset.sum_congr rfl fun i _ => T_tan_sum_halfSpace r δ m hδ hm χtd hχtd_cd Finset.univ _ (fun b _ => ht2 i b) hy)
    have hT_rhs : T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_W a) y =
        (∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) y) +
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_W b) w) y) +
          (∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => DZerotd w a b * G_W b w) y) := by
      rw [hf_eq,
        T_tan_add_halfSpace r δ m hδ hm χtd hχtd_cd
          (sliceCCInf_add (sliceCCInf_sum _ _ fun b _ => ht1 b) (sliceCCInf_sum _ _ hS2_sl))
          (sliceCCInf_sum _ _ fun b _ => ht3 b) hy,
        T_tan_add_halfSpace r δ m hδ hm χtd hχtd_cd
          (sliceCCInf_sum _ _ fun b _ => ht1 b) (sliceCCInf_sum _ _ hS2_sl) hy,
        T_tan_sum_halfSpace r δ m hδ hm χtd hχtd_cd Finset.univ _ (fun b _ => ht1 b) hy,
        hB_lin,
        T_tan_sum_halfSpace r δ m hδ hm χtd hχtd_cd Finset.univ _ (fun b _ => ht3 b) hy]
    have hT_lhs : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd (fun b => T_tan r δ m χtd (G_W b)) a y =
        (∑ b : FormIdx n p q, S_mat a b * atd y * BoundaryCoords.chartNormDeriv S.hn (T_tan r δ m χtd (G_W b)) y) +
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i y a b * BoundaryCoords.chartTanDeriv i (T_tan r δ m χtd (G_W b)) y) +
          (∑ b : FormIdx n p q, DZerotd y a b * T_tan r δ m χtd (G_W b) y) := by
      unfold evalFirstOrderOp; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      congr 1; congr 1
      exact Finset.sum_congr rfl fun b _ => by ring
    have hT_mul : ∀ b, T_tan r δ m χtd (fun w => S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) y =
        S_mat a b * T_tan r δ m χtd (fun w => atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) y := fun b => by
      have hsl_b := sliceCCInf_mul_contDiff hχC_cd (sliceCCInf_mul_contDiff hatd_cd (hvt_sl b))
      have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
          (χtd w : ℂ) * (S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) =
            S_mat a b * ((χtd w : ℂ) * (atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w)) := fun _ _ => by ring
      dsimp only [T_tan]
      rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm (sliceCCInf_const_mul _ hsl_b) heq_w hy,
        tanBesselL2_const_mul_halfSpace r δ m hδ hm _ hsl_b hy]; ring
    have hp_n : (∑ b : FormIdx n p q, S_mat a b * atd y * BoundaryCoords.chartNormDeriv S.hn (T_tan r δ m χtd (G_W b)) y) -
          (∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_W b) w) y) =
        s1 y + s2 y := by
      dsimp only [s1, s2]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hT_mul b]; ring
    have hp_t : (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            DTantd i y a b * BoundaryCoords.chartTanDeriv i (T_tan r δ m χtd (G_W b)) y) -
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_W b) w) y) =
        s3 y + s4 y := by
      dsimp only [s3, s4]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_; ring
    have hp_z : (∑ b : FormIdx n p q, DZerotd y a b * T_tan r δ m χtd (G_W b) y) -
          (∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => DZerotd w a b * G_W b w) y) = s5 y := by
      dsimp only [s5]; rw [← Finset.sum_sub_distrib]
    rw [hT_lhs, hT_rhs, Fin.sum_univ_five]
    dsimp only [five]
    rw [add_assoc (s1 y + s2 y) (s3 y) (s4 y), ← hp_n, ← hp_t, ← hp_z]; ring
  rw [hfive_congr]
  refine (normSqH_sum_le five hfive_mem).trans ?_
  simp only [Fin.sum_univ_five, Fintype.card_fin, Nat.cast_ofNat, five]
  have h5_le : 5 * (normSqH s1 + normSqH s2 + normSqH s3 + normSqH s4 + normSqH s5) ≤
      5 * ((Nq * ∑ a', ∑ b, ‖S_mat a' b‖ ^ 2 * Ba' ^ 2 * Cn) * Rtot +
          (Nq * ∑ a', ∑ b, ‖S_mat a' b‖ ^ 2 * C_rec_b) * Rtot +
          (Ntan * Nq * ∑ a', ∑ i, ∑ b, BT i a' b ^ 2 * Ct i) * Rtot +
          (Ntan * Nq * ∑ a', ∑ i, ∑ b, CDT i a' b * CTi i) * Rtot +
          (Nq * ∑ a', ∑ b, CDZ a' b * Cχ_rpe) * Rtot) :=
    mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (add_le_add (add_le_add hs_bnd1 hs_bnd2) hs_bnd3) hs_bnd4) hs_bnd5)
      (by norm_num)
  refine h5_le.trans (le_of_eq ?_)
  dsimp only [C_tot]
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul, ← mul_assoc]

private lemma pairing_partialChart_comm_Gtot_le {n : ℕ} (r_prev r ε : ℝ) (m : ℕ)
    (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ)) (hr_lo : r_prev ≤ r)
    (hr_hi : r ≤ r_prev + ε / 2) (χtd κtd_fn : C87.ChartSpace n → ℝ)
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (μ : Fin (2 * n)) (w_mult : C87.ChartSpace n → ℂ)
    (hw_cd : ContDiff ℝ ∞ w_mult) (hw_cs : HasCompactSupport w_mult) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ {F G_tot_sch G_W : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ContDiff ℝ ∞ G_tot_sch → HasCompactSupport G_tot_sch →
        ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
        (∀ y : C87.ChartSpace n, y.2 < 0 →
          G_tot_sch y = ((κtd_fn y : ℂ) * (χtd y : ℂ)) *
            TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W z) y) →
        |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (w_mult y *
            (C87.partialChart μ (T_tan r δ m χtd G_tot_sch) y -
              T_tan r δ m χtd (C87.partialChart μ G_tot_sch) y)) ∂volume).re| ≤
          C₁ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            C₂ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) := by
  have hr_le : r ≤ r_prev + ε := by linarith
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  have htot_le : r + (r - r_prev) ≤ (2 * m : ℝ) := by linarith
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  let dχ : C87.ChartSpace n → ℂ := C87.partialChart μ (fun z => (χtd z : ℂ))
  have hdχ_cd : ContDiff ℝ ∞ dχ := (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdχ_cs : HasCompactSupport dχ := HasCompactSupport.of_support_subset_isCompact hχC_cs.isCompact fun w hw => by
    by_contra hnot
    have hev0 : (fun z => (χtd z : ℂ)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport (fun z => (χtd z : ℂ)))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
          fun z hz => image_eq_zero_of_notMem_tsupport (f := fun w => (χtd w : ℂ)) hz⟩
    exact hw (by simp [dχ, C87.partialChart, hev0.fderiv_eq])
  let ψ₁ : C87.ChartSpace n → ℂ := fun y => w_mult y * dχ y
  let ψ₂ : C87.ChartSpace n → ℂ := fun y => w_mult y * (χtd y : ℂ)
  let ϕ₀ : C87.ChartSpace n → ℂ := fun y => (κtd_fn y : ℂ) * (χtd y : ℂ)
  have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := hw_cd.mul hdχ_cd
  have hψ₁_cs : HasCompactSupport ψ₁ := hw_cs.mul_right
  have hψ₂_cd : ContDiff ℝ ∞ ψ₂ := hw_cd.mul hχC_cd
  have hψ₂_cs : HasCompactSupport ψ₂ := hw_cs.mul_right
  have hϕ₀_cd : ContDiff ℝ ∞ ϕ₀ := hκC_cd.mul hχC_cd
  have hϕ₀_cs : HasCompactSupport ϕ₀ := hκC_cs.mul_right
  obtain ⟨Cr1, hCr10, hCr1⟩ := toReal_inner_halfSpace_ratio_mul_tanBessel r_prev r r m hrp_le hm hm htot_le
    ψ₁ (fun w => (χtd w : ℂ) * ϕ₀ w) hψ₁_cd hψ₁_cs (hχC_cd.mul hϕ₀_cd) hχC_cs.mul_right
  obtain ⟨Cr2, hCr20, hCr2⟩ := toReal_inner_halfSpace_ratio_mul_tanBessel r_prev r r m hrp_le hm hm htot_le
    ψ₂ (fun w => dχ w * ϕ₀ w) hψ₂_cd hψ₂_cs (hdχ_cd.mul hϕ₀_cd) hdχ_cs.mul_right
  obtain ⟨Cχ, hCχ0, hCχ⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs (r + (r - r_prev)) m htot_le
  refine ⟨2, (4 : ℝ)⁻¹ * (Cr1 + Cr2) * Cχ, by positivity, by positivity,
    fun {δ} hδ {F} {G_tot_sch} {G_W} hF hF_mem hGt_cd hGt_cs hGW_cd hGW_cs hGt_eq => ?_⟩
  have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport hGW_cd hGW_cs
  have hGW_mem : MemLp G_W 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hGW_cd.continuous.memLp_of_hasCompactSupport hGW_cs : MemLp _ 2 volume).restrict _
  have hχGW_sl := sliceCCInf_mul_contDiff hχC_cd hGW_sl
  have hχGW_mem : MemLp (fun w => (χtd w : ℂ) * G_W w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hχC_cd hχC_cs hGW_mem
  have hGt_sl := sliceCCInf_of_contDiff_hasCompactSupport hGt_cd hGt_cs
  have hGt_mem : MemLp G_tot_sch 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hGt_cd.continuous.memLp_of_hasCompactSupport hGt_cs : MemLp _ 2 volume).restrict _
  have hχGt_sl := sliceCCInf_mul_contDiff hχC_cd hGt_sl
  have hχGt_mem : MemLp (fun w => (χtd w : ℂ) * G_tot_sch w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hχC_cd hχC_cs hGt_mem
  have hdχGt_sl := sliceCCInf_mul_contDiff hdχ_cd hGt_sl
  have hdχGt_mem : MemLp (fun w => dχ w * G_tot_sch w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hdχ_cd hdχ_cs hGt_mem
  have hA1_mem : MemLp (fun y => ψ₁ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch w) y)
      2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hψ₁_cd hψ₁_cs (memLp_tanBesselL2_halfSpace r m hm hδ hχGt_mem).1
  have hA2_mem : MemLp (fun y => ψ₂ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => dχ w * G_tot_sch w) y)
      2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hψ₂_cd hψ₂_cs (memLp_tanBesselL2_halfSpace r m hm hδ hdχGt_mem).1
  have hI1_int : IntegrableOn (fun y => F y * starRingEnd ℂ
      (ψ₁ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch w) y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hF_mem.integrable_mul (hA1_mem.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp))
  have hI2_int : IntegrableOn (fun y => F y * starRingEnd ℂ
      (ψ₂ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => dχ w * G_tot_sch w) y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hF_mem.integrable_mul (hA2_mem.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp))
  have hcongr_int : ∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (w_mult y *
      (C87.partialChart μ (T_tan r δ m χtd G_tot_sch) y - T_tan r δ m χtd (C87.partialChart μ G_tot_sch) y)) ∂volume =
      (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
        (ψ₁ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch w) y) ∂volume) +
      (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
        (ψ₂ y * TangentialBesselOp.tanBesselL2 r δ m (fun w => dχ w * G_tot_sch w) y) ∂volume) := by
    rw [← integral_add hI1_int hI2_int]
    refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
    rw [partialChart_T_tan_comm_eq r hδ m hm hχtd_cd hχtd_cs hGt_cd hGt_cs (fun _ _ => rfl) μ hy]
    dsimp only [ψ₁, ψ₂, dχ]
    simp only [map_add, map_mul, mul_add]
    ring
  rw [hcongr_int, Complex.add_re]
  refine (abs_add_le _ _).trans ?_
  have hb1 := hCr1 hδ (τ := 1) zero_lt_one hF hF_mem hχGt_sl hχGt_mem hχGW_sl hχGW_mem fun w hw => by
    rw [hGt_eq w hw]; ring
  have hb2 := hCr2 hδ (τ := 1) zero_lt_one hF hF_mem hdχGt_sl hdχGt_mem hχGW_sl hχGW_mem fun w hw => by
    rw [hGt_eq w hw]; ring
  have hχ_bnd : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W z)) ≤
      Cχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) :=
    (hCχ hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
      (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ0)
  have hle_sum : 1 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
      (4 * 1)⁻¹ * Cr1 * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W z)) +
      (1 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
      (4 * 1)⁻¹ * Cr2 * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W z))) ≤
      2 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
        (4 : ℝ)⁻¹ * (Cr1 + Cr2) * Cχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) := by
    nlinarith [hχ_bnd, hCr10, hCr20]
  linarith [hb1, hb2, hle_sum]

private lemma chartTanDeriv_T_tan_eq_two_terms {n : ℕ} (r δ : ℝ) (m : ℕ)
    (hδ : 0 < δ) (hm : r ≤ (2 * m : ℝ))
    {χtd : C87.ChartSpace n → ℝ} (hχtd_cd : ContDiff ℝ ∞ χtd)
    {G_f : C87.ChartSpace n → ℂ} (hGf_cd : ContDiff ℝ ∞ G_f) (hGf_cs : HasCompactSupport G_f)
    {G_Φ G_W : C87.ChartSpace n → ℂ}
    (hGf_eq : ∀ y, G_f y = (χtd y : ℂ) * G_W y)
    (hΦ_eq : ∀ y : C87.ChartSpace n, y.2 < 0 → G_Φ y = T_tan r δ m χtd G_W y)
    (i : Fin (2 * n - 1)) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    BoundaryCoords.chartTanDeriv i G_Φ y =
      BoundaryCoords.chartTanDeriv i (fun z => (χtd z : ℂ)) y *
          TangentialBesselOp.tanBesselL2 r δ m G_f y +
        (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (BoundaryCoords.chartTanDeriv i G_f) y := by
  let χtdC : C87.ChartSpace n → ℂ := fun z => (χtd z : ℂ)
  have hχtdC_cd : ContDiff ℝ ∞ χtdC := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hGf_slice := sliceCCInf_of_contDiff_hasCompactSupport hGf_cd hGf_cs
  have heq_f : ∀ w : C87.ChartSpace n, w.2 < 0 → (χtd w : ℂ) * G_W w = G_f w :=
    fun w _ => (hGf_eq w).symm
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) :=
    isOpen_lt continuous_snd continuous_const
  have hev_Φ : G_Φ =ᶠ[𝓝 y] fun w => χtdC w * TangentialBesselOp.tanBesselL2 r δ m G_f w := by
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, fun w hw => ?_⟩
    rw [hΦ_eq w hw]
    simp only [T_tan, χtdC]
    rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm hGf_slice heq_f hw]
  have hL_diff : DifferentiableAt ℝ (TangentialBesselOp.tanBesselL2 r δ m G_f) y := by
    let g := hGf_cs.toSchwartzMap hGf_cd
    have hev_m : TangentialBesselOp.tanBesselL2 r δ m G_f =ᶠ[𝓝 y]
        TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, fun w hw => ?_⟩
      obtain ⟨_, _, hT_eq', _, _⟩ := tanBesselL2_slice_props hGf_slice hδ m hm w.2 hw
      have h1 := hT_eq' w.1
      simp only [Prod.mk.eta] at h1
      rw [h1, tangentialMultFn_eq_fourierInvHat]
      rfl
    have hm_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) r hδ.le m
    have hsch : TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g =
        (TangentialMultiplier.tangentialMultCLM (TangentialBesselOp.tanRegSymbol r δ m) g :
          C87.ChartSpace n → ℂ) :=
      funext fun z => (TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn hm_tg g z).symm
    have hdiff : DifferentiableAt ℝ
        (TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g) y := by
      rw [hsch]
      exact ((TangentialMultiplier.tangentialMultCLM (TangentialBesselOp.tanRegSymbol r δ m) g).smooth ⊤ |>.differentiable
        (by simp)) y
    exact hdiff.congr_of_eventuallyEq hev_m
  let μ : Fin (2 * n) := ⟨i.1, by have := i.isLt; omega⟩
  have hderiv : BoundaryCoords.chartTanDeriv i G_Φ y =
      C87.partialChart μ χtdC y * TangentialBesselOp.tanBesselL2 r δ m G_f y +
        χtdC y * C87.partialChart μ (TangentialBesselOp.tanBesselL2 r δ m G_f) y := by
    change (fderiv ℝ G_Φ y) (C87.chartBasisVec n μ) = _
    rw [hev_Φ.fderiv_eq]
    exact partialChart_mul_leibniz μ ((hχtdC_cd.differentiable (by simp)) y) hL_diff
  have hp_comm := partialChart_tanBesselL2_of_schwartz_eqOn r hδ m hm hGf_cd hGf_cs
    (fun _ _ => rfl) μ hy
  rw [hderiv, hp_comm]
  rfl

private lemma recover_pairing_piece_le {n p q : ℕ} (S : C83.W9.Setting n)
    (r_prev r ε : ℝ) (m : ℕ) (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (_hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (χtd κtd_fn : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (atd atd_inv : C87.ChartSpace n → ℂ)
    (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    (hatdi_cd : ContDiff ℝ ∞ atd_inv) (hatdi_cs : HasCompactSupport atd_inv)
    {Ideg : Type} [Fintype Ideg] [DecidableEq Ideg]
    (S_deg : Matrix Ideg (FormIdx n p q) ℂ) (S_degH : Matrix (FormIdx n p q) Ideg ℂ)
    (DTan_deg : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DZero_deg : C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (hDT_cd : ∀ i a' c, ContDiff ℝ ∞ (fun y => DTan_deg i y a' c))
    (hDT_cs : ∀ i a' c, HasCompactSupport (fun y => DTan_deg i y a' c))
    (hDZ_cd : ∀ a' c, ContDiff ℝ ∞ (fun y => DZero_deg y a' c))
    (hDZ_cs : ∀ a' c, HasCompactSupport (fun y => DZero_deg y a' c)) :
    ∃ C_dir C_low : ℝ, 0 ≤ C_dir ∧ 0 ≤ C_low ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ (F : C87.ChartSpace n → ℂ) (G_Φ G_W : FormIdx n p q → C87.ChartSpace n → ℂ),
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        (∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b)) →
        (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
        (∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m χtd (G_W b) y) →
        ∀ (b : FormIdx n p q),
          |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
              (atd_inv y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) *
                (S_degH.mulVec (fun a' =>
                  evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
                  (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
                    BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
                  (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a')) b) y -
              TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) *
                (S_degH.mulVec (fun a' =>
                  evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
                  (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
                    BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
                  (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a')) b)) y) ∂volume).re| ≤
            τ * (∑ a' : Ideg, normSqH (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a')) +
              ((4 * τ)⁻¹ * C_dir + C_low) *
                (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
  have hr_le : r ≤ r_prev + ε := by linarith
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  have hs_le : r - 1 ≤ r_prev := by linarith
  have htot1_le : r + (r - 1 - r_prev) ≤ (2 * m : ℝ) := by linarith
  have htot2_le : r + (r - r_prev) ≤ (2 * m : ℝ) := by linarith
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  let dχ : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i =>
    BoundaryCoords.chartTanDeriv i (fun z => (χtd z : ℂ))
  have hdχ_cd : ∀ i, ContDiff ℝ ∞ (dχ i) := fun i =>
    (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdχ_cs : ∀ i, HasCompactSupport (dχ i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hχC_cs.isCompact fun w hw => by
      by_contra hnot
      have hev0 : (fun z => (χtd z : ℂ)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (fun z => (χtd z : ℂ)))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun z hz => image_eq_zero_of_notMem_tsupport (f := fun w => (χtd w : ℂ)) hz⟩
      exact hw (by simp [dχ, BoundaryCoords.chartTanDeriv, C87.partialChart, hev0.fderiv_eq])
  let dκ : C87.ChartSpace n → ℂ := BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ))
  have hdκ_cd : ContDiff ℝ ∞ dκ := (hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdκ_cs : HasCompactSupport dκ :=
    HasCompactSupport.of_support_subset_isCompact hκC_cs.isCompact fun w hw => by
      by_contra hnot
      have hev0 : (fun z => (κtd_fn z : ℂ)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (fun z => (κtd_fn z : ℂ)))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun z hz => image_eq_zero_of_notMem_tsupport (f := fun w => (κtd_fn w : ℂ)) hz⟩
      exact hw (by simp [dκ, BoundaryCoords.chartNormDeriv, C87.partialChart, hev0.fderiv_eq])
  let M_dir : FormIdx n p q → Ideg → C87.ChartSpace n → ℂ := fun b a' w =>
    ((χtd w : ℂ) * S_degH b a') * (κtd_fn w : ℂ)
  have hMd_cd : ∀ b a', ContDiff ℝ ∞ (M_dir b a') := fun b a' =>
    ((hχC_cd.mul contDiff_const).mul hκC_cd)
  have hMd_cs : ∀ b a', HasCompactSupport (M_dir b a') := fun b a' =>
    ((hχC_cs.mul_right).mul_right)
  have hBd_ex : ∀ b a', ∃ B : ℝ, 0 ≤ B ∧ ∀ y, ‖M_dir b a' y‖ ≤ B := fun b a' =>
    let ⟨B, hB⟩ := (hMd_cs b a').exists_bound_of_continuous (hMd_cd b a').continuous
    ⟨max B 0, le_max_right _ _, fun y => (hB y).trans (le_max_left _ _)⟩
  choose Bd hBd0 hBd_le using hBd_ex
  let M_tan : FormIdx n p q → Fin (2 * n - 1) → FormIdx n p q → C87.ChartSpace n → ℂ :=
    fun b i c w => - ∑ a' : Ideg, (M_dir b a' w) * DTan_deg i w a' c
  have hMt_cd : ∀ b i c, ContDiff ℝ ∞ (M_tan b i c) := fun b i c =>
    (ContDiff.sum fun a' _ => (hMd_cd b a').mul (hDT_cd i a' c)).neg
  have hMt_cs : ∀ b i c, HasCompactSupport (M_tan b i c) := fun b i c =>
    (hasCompactSupport_sum fun a' _ => (hMd_cs b a').mul_right).neg
  let Z_rem : FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun b c w =>
    ∑ a' : Ideg, (χtd w : ℂ) * S_degH b a' * (atd w * S_deg a' c * dκ w - (κtd_fn w : ℂ) * DZero_deg w a' c)
  have hZr_cd : ∀ b c, ContDiff ℝ ∞ (Z_rem b c) := fun b c =>
    ContDiff.sum fun a' _ => (hχC_cd.mul contDiff_const).mul
      (((hatd_cd.mul contDiff_const).mul hdκ_cd).sub (hκC_cd.mul (hDZ_cd a' c)))
  have hZr_cs : ∀ b c, HasCompactSupport (Z_rem b c) := fun b c =>
    hasCompactSupport_sum fun a' _ => hχC_cs.mul_right.mul_right
  obtain ⟨Cdir0, hCdir00, hCdir0⟩ :=
    toReal_inner_halfSpace_ratio_comm_direct r_prev r m hrp_le hm hs_le atd_inv hatdi_cd hatdi_cs
  have hCt_ex : ∀ p_idx : FormIdx n p q × Fin (2 * n - 1) × FormIdx n p q,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
        ∀ {F G_tot G_f : C87.ChartSpace n → ℂ},
          SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          SliceCCInfOnHalfSpace G_tot → MemLp G_tot 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          ContDiff ℝ ∞ G_f → HasCompactSupport G_f →
          (∀ y : C87.ChartSpace n, y.2 < 0 →
            G_tot y = (M_tan p_idx.1 p_idx.2.1 p_idx.2.2 y * dχ p_idx.2.1 y) *
                TangentialBesselOp.tanBesselL2 r δ m G_f y +
              (M_tan p_idx.1 p_idx.2.1 p_idx.2.2 y * (χtd y : ℂ)) *
                TangentialBesselOp.tanBesselL2 r δ m (BoundaryCoords.chartTanDeriv p_idx.2.1 G_f) y) →
            |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (atd_inv y * TangentialBesselOp.tanBesselL2 r δ m G_tot y -
                TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * G_tot w) y) ∂volume).re| ≤
              τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m G_f) := fun p_idx =>
    toReal_inner_halfSpace_ratio_comm_chartTanDeriv_split r_prev r r m hrp_le hm hm htot2_le p_idx.2.1
      atd_inv (fun y => M_tan p_idx.1 p_idx.2.1 p_idx.2.2 y * dχ p_idx.2.1 y)
      (fun y => M_tan p_idx.1 p_idx.2.1 p_idx.2.2 y * (χtd y : ℂ))
      hatdi_cd hatdi_cs ((hMt_cd _ _ _).mul (hdχ_cd _)) (hMt_cs _ _ _).mul_right
      ((hMt_cd _ _ _).mul hχC_cd) (hMt_cs _ _ _).mul_right
  choose Ct hCt0 hCt using hCt_ex
  have hCz_ex : ∀ p_idx : FormIdx n p q × FormIdx n p q,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
        ∀ {F G f : C87.ChartSpace n → ℂ},
          SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          (∀ y : C87.ChartSpace n, y.2 < 0 →
            G y = (Z_rem p_idx.1 p_idx.2 y * (χtd y : ℂ)) * TangentialBesselOp.tanBesselL2 r δ m f y) →
            |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (atd_inv y * TangentialBesselOp.tanBesselL2 r δ m G y -
                TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * G w) y) ∂volume).re| ≤
              τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m f) := fun p_idx =>
    toReal_inner_halfSpace_ratio_comm_tanBessel r_prev r r m hrp_le hm hm htot1_le
      atd_inv (fun y => Z_rem p_idx.1 p_idx.2 y * (χtd y : ℂ)) hatdi_cd hatdi_cs
      ((hZr_cd _ _).mul hχC_cd) (hZr_cs _ _).mul_right
  choose Cz hCz0 hCz using hCz_ex
  obtain ⟨Cχ_hi, hCχ_hi0, hCχ_hi⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs (r + (r - r_prev)) m htot2_le
  obtain ⟨Cχ_lo, hCχ_lo0, hCχ_lo⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs (r + (r - 1 - r_prev)) m htot1_le
  let Ndeg : ℝ := max (Fintype.card Ideg : ℝ) 1
  let Bmax : ℝ := ∑ b : FormIdx n p q, ∑ a' : Ideg, Bd b a' ^ 2 + 1
  let C_dir_res : ℝ := Cdir0 * (Fintype.card Ideg : ℝ) * (Ndeg * Bmax)
  let C_low_F : ℝ := (Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) +
    (Fintype.card (FormIdx n p q) : ℝ)
  let C_low_G : ℝ := (4 : ℝ)⁻¹ * ((∑ p_idx : FormIdx n p q × Fin (2 * n - 1) × FormIdx n p q, Ct p_idx) * Cχ_hi +
    (∑ p_idx : FormIdx n p q × FormIdx n p q, Cz p_idx) * Cχ_lo)
  let C_low_res : ℝ := max C_low_F C_low_G
  have hCdir_nn : 0 ≤ C_dir_res := by
    dsimp only [C_dir_res, Ndeg, Bmax]
    exact mul_nonneg (mul_nonneg hCdir00 (Nat.cast_nonneg _))
      (mul_nonneg (le_trans zero_le_one (le_max_right _ _))
        (add_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a' _ => sq_nonneg (Bd b a')) zero_le_one))
  have hClow_nn : 0 ≤ C_low_res := by
    dsimp only [C_low_res, C_low_F]
    exact le_max_of_le_left (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  refine ⟨C_dir_res, C_low_res, hCdir_nn, hClow_nn,
    fun {δ} hδ {τ} hτ F G_Φ G_W hF hF_mem hGΦ hGW hΦ_eq b => ?_⟩
  let DΦ : Ideg → C87.ChartSpace n → ℂ := fun a' => evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a'
  have hDΦ_cd : ∀ a', ContDiff ℝ ∞ (DΦ a') := fun a' => by
    unfold DΦ evalFirstOrderOp BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv C87.partialChart
    refine ((hatd_cd.mul (ContDiff.sum fun c _ => contDiff_const.mul
        (((hGΦ c).1.fderiv_right (by simp)).clm_apply contDiff_const))).add
      (ContDiff.sum fun i _ => ContDiff.sum fun c _ => (hDT_cd i a' c).mul
        (((hGΦ c).1.fderiv_right (by simp)).clm_apply contDiff_const))).add
      (ContDiff.sum fun c _ => (hDZ_cd a' c).mul (hGΦ c).1)
  have hDΦ_cs : ∀ a', HasCompactSupport (DΦ a') := fun a' => by
    have h_eq : DΦ a' = fun w =>
        atd w * (∑ c : FormIdx n p q, S_deg a' c * BoundaryCoords.chartNormDeriv S.hn (G_Φ c) w) +
        (∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, DTan_deg i w a' c * BoundaryCoords.chartTanDeriv i (G_Φ c) w) +
        (∑ c : FormIdx n p q, DZero_deg w a' c * G_Φ c w) := funext fun w => by
      simp [DΦ, evalFirstOrderOp, Matrix.mulVec, dotProduct]
    rw [h_eq]
    have h_tan : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n - 1))), HasCompactSupport (fun w =>
        ∑ c : FormIdx n p q, DTan_deg i w a' c * BoundaryCoords.chartTanDeriv i (G_Φ c) w) := fun i _ =>
      hasCompactSupport_sum (f := fun c w => DTan_deg i w a' c * BoundaryCoords.chartTanDeriv i (G_Φ c) w)
        fun c _ => (hDT_cs i a' c).mul_right
    have h_zero : HasCompactSupport (fun w => ∑ c : FormIdx n p q, DZero_deg w a' c * G_Φ c w) :=
      hasCompactSupport_sum (f := fun c w => DZero_deg w a' c * G_Φ c w) fun c _ => (hDZ_cs a' c).mul_right
    exact (hatd_cs.mul_right.add (hasCompactSupport_sum h_tan)).add h_zero
  let H_dir : Ideg → C87.ChartSpace n → ℂ := fun a' w => M_dir b a' w * DΦ a' w
  let H_tan : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx w =>
    M_tan b p_idx.1 p_idx.2 w * BoundaryCoords.chartTanDeriv p_idx.1 (G_Φ p_idx.2) w
  let H_zero : FormIdx n p q → C87.ChartSpace n → ℂ := fun c w => Z_rem b c w * G_Φ c w
  have hHd_cd : ∀ a', ContDiff ℝ ∞ (H_dir a') := fun a' => (hMd_cd b a').mul (hDΦ_cd a')
  have hHd_cs : ∀ a', HasCompactSupport (H_dir a') := fun a' => (hMd_cs b a').mul_right
  have hHt_cd : ∀ p_idx, ContDiff ℝ ∞ (H_tan p_idx) := fun p_idx =>
    (hMt_cd b p_idx.1 p_idx.2).mul
      ((((hGΦ p_idx.2).1.fderiv_right (by simp)).clm_apply contDiff_const))
  have hHt_cs : ∀ p_idx, HasCompactSupport (H_tan p_idx) := fun p_idx => (hMt_cs b p_idx.1 p_idx.2).mul_right
  have hHz_cd : ∀ c, ContDiff ℝ ∞ (H_zero c) := fun c => (hZr_cd b c).mul (hGΦ c).1
  have hHz_cs : ∀ c, HasCompactSupport (H_zero c) := fun c => (hZr_cs b c).mul_right
  have h_decomp : ∀ w,
      (χtd w : ℂ) * (S_degH.mulVec (fun a' =>
        evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
        (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
          BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
        (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a')) b =
      (∑ a' : Ideg, H_dir a' w) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, H_tan p_idx w) +
        (∑ c : FormIdx n p q, H_zero c w) := fun w => by
    have hrem : ∀ a',
        evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
        (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
          BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
        (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a' =
        (κtd_fn w : ℂ) * DΦ a' w -
          (κtd_fn w : ℂ) * (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
            BoundaryCoords.chartTanDeriv i (G_Φ c) w) a') -
          (κtd_fn w : ℂ) * (DZero_deg w).mulVec (fun c => G_Φ c w) a' +
          atd w * (S_deg.mulVec (fun c => dκ w * G_Φ c w)) a' := fun a' => by
      have hnb : ∀ c, BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ) * G_Φ c z) w =
          dκ w * G_Φ c w + (κtd_fn w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_Φ c) w := fun c =>
        chartNormDeriv_mul_leibniz S.hn ((hκC_cd.differentiable (by simp)) w)
          (((hGΦ c).1.differentiable (by simp)) w)
      have hL :
          evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
            (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
              BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
            (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a' =
            atd w * (S_deg.mulVec (fun c =>
              BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ) * G_Φ c z) w)) a' := by
        unfold evalFirstOrderOp
        have h_z_w : (fun c => (κtd_fn w : ℂ) * G_Φ c w) =
            (fun c => (κtd_fn w : ℂ) * G_Φ c w) := rfl
        ring
      have hR :
          (κtd_fn w : ℂ) * DΦ a' w -
            (κtd_fn w : ℂ) * (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
              BoundaryCoords.chartTanDeriv i (G_Φ c) w) a') -
            (κtd_fn w : ℂ) * (DZero_deg w).mulVec (fun c => G_Φ c w) a' =
            (κtd_fn w : ℂ) * (atd w * (S_deg.mulVec (fun c =>
              BoundaryCoords.chartNormDeriv S.hn (G_Φ c) w)) a') := by
        unfold DΦ evalFirstOrderOp
        ring
      rw [hL, hR]
      simp only [Matrix.mulVec, dotProduct, hnb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun _ _ => by ring
    have h_mv : (S_degH.mulVec (fun a' =>
          evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
          (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
            BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
          (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a')) b =
        ∑ a' : Ideg, S_degH b a' *
          ((κtd_fn w : ℂ) * DΦ a' w -
            (κtd_fn w : ℂ) * (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
              BoundaryCoords.chartTanDeriv i (G_Φ c) w) a') -
            (κtd_fn w : ℂ) * (DZero_deg w).mulVec (fun c => G_Φ c w) a' +
            atd w * (S_deg.mulVec (fun c => dκ w * G_Φ c w)) a') :=
      Finset.sum_congr rfl fun a' _ => congrArg (S_degH b a' * ·) (hrem a')
    rw [h_mv, Finset.mul_sum]
    rw [Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => H_tan p_idx w)]
    simp only [H_dir, H_tan, H_zero, M_dir, M_tan, Z_rem]
    have hsplit_a : ∀ (f1 f2 f3 : Ideg → ℂ),
        ∑ a' : Ideg, (f1 a' + f2 a' + f3 a') = (∑ a', f1 a') + (∑ a', f2 a') + (∑ a', f3 a') := fun f1 f2 f3 => by
      simp_rw [Finset.sum_add_distrib]
    have hlhs : (∑ a' : Ideg, (χtd w : ℂ) * (S_degH b a' * ((κtd_fn w : ℂ) * DΦ a' w -
          (κtd_fn w : ℂ) * ∑ x, (DTan_deg x w).mulVec (fun c => BoundaryCoords.chartTanDeriv x (G_Φ c) w) a' -
          (κtd_fn w : ℂ) * (DZero_deg w).mulVec (fun c => G_Φ c w) a' +
          atd w * (S_deg.mulVec (fun c => dκ w * G_Φ c w)) a'))) =
        ∑ a' : Ideg,
          (((χtd w : ℂ) * S_degH b a' * (κtd_fn w : ℂ) * DΦ a' w) +
            (∑ x : Fin (2 * n - 1), ∑ x_1 : FormIdx n p q,
              -(((χtd w : ℂ) * S_degH b a' * (κtd_fn w : ℂ)) * DTan_deg x w a' x_1 *
                BoundaryCoords.chartTanDeriv x (G_Φ x_1) w)) +
            (∑ x : FormIdx n p q,
              (χtd w : ℂ) * S_degH b a' * (atd w * S_deg a' x * dκ w - (κtd_fn w : ℂ) * DZero_deg w a' x) * G_Φ x w)) := by
      refine Finset.sum_congr rfl fun a' _ => ?_
      let K : ℂ := (χtd w : ℂ) * S_degH b a'
      have hT_c : K * ((κtd_fn w : ℂ) * ∑ x : Fin (2 * n - 1),
            (DTan_deg x w).mulVec (fun c => BoundaryCoords.chartTanDeriv x (G_Φ c) w) a') =
          -∑ x : Fin (2 * n - 1), ∑ x_1 : FormIdx n p q,
            -(((χtd w : ℂ) * S_degH b a' * (κtd_fn w : ℂ)) * DTan_deg x w a' x_1 *
              BoundaryCoords.chartTanDeriv x (G_Φ x_1) w) := by
        dsimp only [K]; simp only [Matrix.mulVec, dotProduct]
        simp_rw [Finset.mul_sum, Finset.sum_neg_distrib, neg_neg]
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
      have hZ_c : K * ((κtd_fn w : ℂ) * (DZero_deg w).mulVec (fun c => G_Φ c w) a') =
          ∑ x : FormIdx n p q, ((χtd w : ℂ) * S_degH b a' * ((κtd_fn w : ℂ) * DZero_deg w a' x) * G_Φ x w) := by
        dsimp only [K]; simp only [Matrix.mulVec, dotProduct]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_; ring
      have hN_c : K * (atd w * (S_deg.mulVec (fun c => dκ w * G_Φ c w)) a') =
          ∑ x : FormIdx n p q, ((χtd w : ℂ) * S_degH b a' * (atd w * S_deg a' x * dκ w) * G_Φ x w) := by
        dsimp only [K]; simp only [Matrix.mulVec, dotProduct]
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ => ?_; ring
      have h_sub : (∑ x : FormIdx n p q,
            (χtd w : ℂ) * S_degH b a' * (atd w * S_deg a' x * dκ w - (κtd_fn w : ℂ) * DZero_deg w a' x) * G_Φ x w) =
          (∑ x : FormIdx n p q, ((χtd w : ℂ) * S_degH b a' * (atd w * S_deg a' x * dκ w) * G_Φ x w)) -
            ∑ x : FormIdx n p q, ((χtd w : ℂ) * S_degH b a' * ((κtd_fn w : ℂ) * DZero_deg w a' x) * G_Φ x w) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun _ _ => ?_; ring
      rw [← mul_assoc]
      change K * _ = _
      rw [mul_add K, mul_sub K, mul_sub K, hT_c, hZ_c, hN_c, h_sub]
      dsimp only [K]; ring
    have h1_sum : (∑ a' : Ideg, (χtd w : ℂ) * S_degH b a' * (κtd_fn w : ℂ) * DΦ a' w) =
        ∑ a' : Ideg, (χtd w : ℂ) * S_degH b a' * (κtd_fn w : ℂ) * DΦ a' w := rfl
    have h2_sum : (∑ a' : Ideg, ∑ x : Fin (2 * n - 1), ∑ x_1 : FormIdx n p q,
          -(((χtd w : ℂ) * S_degH b a' * (κtd_fn w : ℂ)) * DTan_deg x w a' x_1 *
            BoundaryCoords.chartTanDeriv x (G_Φ x_1) w)) =
        ∑ x : Fin (2 * n - 1), ∑ x_1 : FormIdx n p q,
          (-∑ a' : Ideg, (χtd w : ℂ) * S_degH b a' * (κtd_fn w : ℂ) * DTan_deg x w a' x_1) *
            BoundaryCoords.chartTanDeriv x (G_Φ x_1) w := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset Ideg))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (s := (Finset.univ : Finset Ideg))]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Finset.sum_neg_distrib, Finset.sum_mul, neg_mul]
    have h3_sum : (∑ a' : Ideg, ∑ x : FormIdx n p q,
          (χtd w : ℂ) * S_degH b a' * (atd w * S_deg a' x * dκ w - (κtd_fn w : ℂ) * DZero_deg w a' x) * G_Φ x w) =
        ∑ c : FormIdx n p q,
          (∑ a' : Ideg, (χtd w : ℂ) * S_degH b a' * (atd w * S_deg a' c * dκ w - (κtd_fn w : ℂ) * DZero_deg w a' c)) *
            G_Φ c w := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset Ideg))]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Finset.sum_mul]
    rw [hlhs, hsplit_a, h1_sum, h2_sum, h3_sum]
  let termDiff : (C87.ChartSpace n → ℂ) → C87.ChartSpace n → ℂ := fun G y =>
    atd_inv y * TangentialBesselOp.tanBesselL2 r δ m G y -
      TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * G w) y
  have hterm_int : ∀ G, ContDiff ℝ ∞ G → HasCompactSupport G →
      IntegrableOn (fun y => F y * starRingEnd ℂ (termDiff G y)) (C83.W9.HalfSpaceOpen n) volume :=
    fun G hG_cd hG_cs => by
      have hG_mem : MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
        (hG_cd.continuous.memLp_of_hasCompactSupport hG_cs : MemLp _ 2 volume).restrict _
      have haG_mem : MemLp (fun w => atd_inv w * G w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
        memLp_mul_bounded hatdi_cd hatdi_cs hG_mem
      have ht1 := memLp_mul_bounded hatdi_cd hatdi_cs (memLp_tanBesselL2_halfSpace r m hm hδ hG_mem).1
      have ht2 := (memLp_tanBesselL2_halfSpace r m hm hδ haG_mem).1
      exact hF_mem.integrable_mul ((ht1.sub ht2).star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [termDiff]))
  have h_sum_split : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (G : ι → C87.ChartSpace n → ℂ)
      (hG_cd : ∀ i, ContDiff ℝ ∞ (G i)) (hG_cs : ∀ i, HasCompactSupport (G i)),
      ∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (fun w => ∑ i : ι, G i w) y) ∂volume =
        ∑ i : ι, ∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (G i) y) ∂volume := by
    intro ι _ _ G hG_cd hG_cs
    have hsl : ∀ i ∈ (Finset.univ : Finset ι), SliceCCInfOnHalfSpace (G i) :=
      fun i _ => sliceCCInf_of_contDiff_hasCompactSupport (hG_cd i) (hG_cs i)
    have hmsl : ∀ i ∈ (Finset.univ : Finset ι), SliceCCInfOnHalfSpace (fun w => atd_inv w * G i w) :=
      fun i _ => sliceCCInf_of_contDiff_hasCompactSupport (hatdi_cd.mul (hG_cd i)) (hatdi_cs.mul_right)
    have hsum_congr :
        ∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (fun w => ∑ i : ι, G i w) y) ∂volume =
        ∫ y in C83.W9.HalfSpaceOpen n, ∑ i : ι, F y * starRingEnd ℂ (termDiff (G i) y) ∂volume := by
      refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
      have hs1 := tanBesselL2_sum_halfSpace r δ m hδ hm Finset.univ G hsl hy
      have hs2 : TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ∑ i : ι, G i w) y =
          ∑ i : ι, TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * G i w) y := by
        have heq : (fun w => atd_inv w * ∑ i : ι, G i w) = fun w => ∑ i : ι, atd_inv w * G i w :=
          funext fun w => Finset.mul_sum _ _ _
        rw [heq]
        exact tanBesselL2_sum_halfSpace r δ m hδ hm Finset.univ (fun i w => atd_inv w * G i w) hmsl hy
      dsimp only [termDiff]
      rw [hs1, hs2, Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
    rw [hsum_congr]
    exact integral_finsetSum Finset.univ fun i _ => hterm_int (G i) (hG_cd i) (hG_cs i)
  let G1 := fun w => ∑ a' : Ideg, H_dir a' w
  let G2 := fun w => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, H_tan p_idx w
  let G3 := fun w => ∑ c : FormIdx n p q, H_zero c w
  have hG1_cd : ContDiff ℝ ∞ G1 := ContDiff.sum fun a' _ => hHd_cd a'
  have hG1_cs : HasCompactSupport G1 := hasCompactSupport_sum fun a' _ => hHd_cs a'
  have hG2_cd : ContDiff ℝ ∞ G2 := ContDiff.sum fun p_idx _ => hHt_cd p_idx
  have hG2_cs : HasCompactSupport G2 := hasCompactSupport_sum fun p_idx _ => hHt_cs p_idx
  have hG3_cd : ContDiff ℝ ∞ G3 := ContDiff.sum fun c _ => hHz_cd c
  have hG3_cs : HasCompactSupport G3 := hasCompactSupport_sum fun c _ => hHz_cs c
  have h_full_eq :
      (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
          (atd_inv y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) *
            (S_degH.mulVec (fun a' =>
              evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
              (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
                BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
              (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a')) b) y -
          TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) *
            (S_degH.mulVec (fun a' =>
              evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
              (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
                BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
              (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a')) b)) y) ∂volume) =
      (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G1 y) ∂volume) +
        (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G2 y) ∂volume) +
        (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G3 y) ∂volume) := by
    have hfun : ∀ w, (χtd w : ℂ) *
        (S_degH.mulVec (fun a' =>
          evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
          (∑ i : Fin (2 * n - 1), (DTan_deg i w).mulVec (fun c =>
            BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
          (DZero_deg w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a')) b =
        (G1 w + G2 w) + G3 w := h_decomp
    simp_rw [hfun]
    have hG12_cd : ContDiff ℝ ∞ (fun w => G1 w + G2 w) := hG1_cd.add hG2_cd
    have hG12_cs : HasCompactSupport (fun w => G1 w + G2 w) := hG1_cs.add hG2_cs
    have hcongr :
        (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (fun w => (G1 w + G2 w) + G3 w) y) ∂volume) =
        (∫ y in C83.W9.HalfSpaceOpen n,
          (F y * starRingEnd ℂ (termDiff G1 y) + F y * starRingEnd ℂ (termDiff G2 y)) +
          F y * starRingEnd ℂ (termDiff G3 y) ∂volume) := by
      refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
      have ha1 := tanBesselL2_add_halfSpace r δ m hδ hm
        (sliceCCInf_of_contDiff_hasCompactSupport hG12_cd hG12_cs)
        (sliceCCInf_of_contDiff_hasCompactSupport hG3_cd hG3_cs) hy
      have ha2 := tanBesselL2_add_halfSpace r δ m hδ hm
        (sliceCCInf_of_contDiff_hasCompactSupport hG1_cd hG1_cs)
        (sliceCCInf_of_contDiff_hasCompactSupport hG2_cd hG2_cs) hy
      have hb1 : TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((G1 w + G2 w) + G3 w)) y =
          TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * (G1 w + G2 w)) y +
            TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * G3 w) y := by
        rw [show (fun w => atd_inv w * ((G1 w + G2 w) + G3 w)) =
            fun w => atd_inv w * (G1 w + G2 w) + atd_inv w * G3 w from funext fun w => mul_add _ _ _]
        exact tanBesselL2_add_halfSpace r δ m hδ hm
          (sliceCCInf_of_contDiff_hasCompactSupport (hatdi_cd.mul hG12_cd) hatdi_cs.mul_right)
          (sliceCCInf_of_contDiff_hasCompactSupport (hatdi_cd.mul hG3_cd) hatdi_cs.mul_right) hy
      have hb2 : TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * (G1 w + G2 w)) y =
          TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * G1 w) y +
            TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * G2 w) y := by
        rw [show (fun w => atd_inv w * (G1 w + G2 w)) =
            fun w => atd_inv w * G1 w + atd_inv w * G2 w from funext fun w => mul_add _ _ _]
        exact tanBesselL2_add_halfSpace r δ m hδ hm
          (sliceCCInf_of_contDiff_hasCompactSupport (hatdi_cd.mul hG1_cd) hatdi_cs.mul_right)
          (sliceCCInf_of_contDiff_hasCompactSupport (hatdi_cd.mul hG2_cd) hatdi_cs.mul_right) hy
      dsimp only [termDiff]
      rw [ha1, ha2, hb1, hb2]
      simp only [map_add, map_sub, mul_add]
      ring
    have hint12 : IntegrableOn (fun y => F y * starRingEnd ℂ (termDiff G1 y) + F y * starRingEnd ℂ (termDiff G2 y))
        (C83.W9.HalfSpaceOpen n) volume :=
      (hterm_int G1 hG1_cd hG1_cs).add (hterm_int G2 hG2_cd hG2_cs)
    rw [hcongr, integral_add hint12 (hterm_int G3 hG3_cd hG3_cs),
      integral_add (hterm_int G1 hG1_cd hG1_cs) (hterm_int G2 hG2_cd hG2_cs)]
  have hb_dir :
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G1 y) ∂volume).re| ≤
        (4 * τ)⁻¹ * C_dir_res * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
          τ * ∑ a' : Ideg, normSqH (DΦ a') := by
    have hsp1 := h_sum_split H_dir hHd_cd hHd_cs
    dsimp only [G1]
    rw [hsp1, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hNdeg_pos : (0 : ℝ) < Ndeg := lt_max_of_lt_right zero_lt_one
    have hBm : (0 : ℝ) < Bmax :=
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) zero_lt_one
    let τ₁ : ℝ := τ / (Ndeg * Bmax)
    have hτ₁ : 0 < τ₁ := div_pos hτ (mul_pos hNdeg_pos hBm)
    calc ∑ a' : Ideg, |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (H_dir a') y) ∂volume).re|
        ≤ ∑ a' : Ideg, ((4 * τ₁)⁻¹ * Cdir0 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            τ₁ * normSqH (H_dir a')) := by
          refine Finset.sum_le_sum fun a' _ => ?_
          exact hCdir0 hδ hτ₁ hF hF_mem (sliceCCInf_of_contDiff_hasCompactSupport (hHd_cd a') (hHd_cs a'))
            (((hHd_cd a').continuous.memLp_of_hasCompactSupport (hHd_cs a') : MemLp _ 2 volume).restrict
              (C83.W9.HalfSpaceOpen n))
      _ ≤ ∑ a' : Ideg, ((4 * τ)⁻¹ * (Cdir0 * (Ndeg * Bmax)) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            (τ / Ndeg) * normSqH (DΦ a')) := by
          refine Finset.sum_le_sum fun a' _ => add_le_add ?_ ?_
          · have h4 : (4 * τ₁)⁻¹ = (4 * τ)⁻¹ * (Ndeg * Bmax) := by
              dsimp only [τ₁]
              field_simp [hτ.ne']
            rw [h4]
            exact le_of_eq (by ring)
          · have hnb : normSqH (H_dir a') ≤ Bd b a' ^ 2 * normSqH (DΦ a') :=
              normSqH_bdd_mul_le (hBd0 b a') (hBd_le b a')
                (((hDΦ_cd a').continuous.memLp_of_hasCompactSupport (hDΦ_cs a') : MemLp _ 2 volume).restrict
                  (C83.W9.HalfSpaceOpen n))
            have hBd_le_Bmax : Bd b a' ^ 2 ≤ Bmax := by
              have h1 : Bd b a' ^ 2 ≤ ∑ a'' : Ideg, Bd b a'' ^ 2 :=
                Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a')
              have h2 : ∑ a'' : Ideg, Bd b a'' ^ 2 ≤ ∑ b' : FormIdx n p q, ∑ a'' : Ideg, Bd b' a'' ^ 2 :=
                Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ b)
              exact (h1.trans h2).trans (le_add_of_nonneg_right zero_le_one)
            calc τ₁ * normSqH (H_dir a') ≤ τ₁ * (Bd b a' ^ 2 * normSqH (DΦ a')) :=
                  mul_le_mul_of_nonneg_left hnb hτ₁.le
              _ ≤ τ₁ * (Bmax * normSqH (DΦ a')) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hBd_le_Bmax (normSqH_nonneg _)) hτ₁.le
              _ = (τ / Ndeg) * normSqH (DΦ a') := by
                  dsimp only [τ₁]
                  field_simp [hBm.ne']
      _ = (Fintype.card Ideg : ℝ) * ((4 * τ)⁻¹ * (Cdir0 * (Ndeg * Bmax)) *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F)) +
            (τ / Ndeg) * ∑ a' : Ideg, normSqH (DΦ a') := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ (4 * τ)⁻¹ * C_dir_res * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            τ * ∑ a' : Ideg, normSqH (DΦ a') := by
          have hsec : (τ / Ndeg) * ∑ a' : Ideg, normSqH (DΦ a') ≤ τ * ∑ a' : Ideg, normSqH (DΦ a') := by
            have hle1 : τ / Ndeg ≤ τ := (div_le_iff₀ hNdeg_pos).mpr
              ((le_mul_iff_one_le_right hτ).mpr (le_max_right _ _))
            exact mul_le_mul_of_nonneg_right hle1 (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
          have hfst : (Fintype.card Ideg : ℝ) * ((4 * τ)⁻¹ * (Cdir0 * (Ndeg * Bmax)) *
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F)) =
              (4 * τ)⁻¹ * C_dir_res * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) := by
            dsimp only [C_dir_res]; ring
          rw [hfst]
          exact add_le_add le_rfl hsec
  have hb_tan :
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G2 y) ∂volume).re| ≤
        (Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
          ((4 : ℝ)⁻¹ * (∑ p_idx : FormIdx n p q × Fin (2 * n - 1) × FormIdx n p q, Ct p_idx) * Cχ_hi) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    have hsp2 := h_sum_split H_tan hHt_cd hHt_cs
    dsimp only [G2]
    rw [hsp2, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (H_tan p_idx) y) ∂volume).re|
        ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            (1 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
              (4 : ℝ)⁻¹ * (Ct (b, p_idx.1, p_idx.2) * Cχ_hi) *
                normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) := by
          refine Finset.sum_le_sum fun p_idx _ => ?_
          let G_f : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * G_W p_idx.2 w
          have hGf_cd : ContDiff ℝ ∞ G_f := hχC_cd.mul (hGW p_idx.2).1
          have hGf_cs : HasCompactSupport G_f := hχC_cs.mul_right
          have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport (hGW p_idx.2).1 (hGW p_idx.2).2
          have hGW_mem : MemLp (G_W p_idx.2) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hGW p_idx.2).1.continuous.memLp_of_hasCompactSupport (hGW p_idx.2).2 : MemLp _ 2 volume).restrict _
          have hb := hCt (b, p_idx.1, p_idx.2) hδ (τ := 1) zero_lt_one hF hF_mem
            (sliceCCInf_of_contDiff_hasCompactSupport (hHt_cd p_idx) (hHt_cs p_idx))
            (((hHt_cd p_idx).continuous.memLp_of_hasCompactSupport (hHt_cs p_idx) : MemLp _ 2 volume).restrict
              (C83.W9.HalfSpaceOpen n))
            hGf_cd hGf_cs fun y hy => by
              have hder := chartTanDeriv_T_tan_eq_two_terms r δ m hδ hm hχtd_cd hGf_cd hGf_cs
                (fun _ => rfl) (hΦ_eq p_idx.2) p_idx.1 hy
              dsimp only [H_tan]
              rw [hder]
              ring
          have hχ_b : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m G_f) ≤
              Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2)) :=
            (hCχ_hi hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ_hi0)
          calc |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (H_tan p_idx) y) ∂volume).re|
              ≤ 1 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                  (4 * 1)⁻¹ * Ct (b, p_idx.1, p_idx.2) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m G_f) := hb
            _ ≤ 1 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                  (4 : ℝ)⁻¹ * (Ct (b, p_idx.1, p_idx.2) * Cχ_hi) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2)) := by
                have h41 : (4 * (1 : ℝ))⁻¹ = (4 : ℝ)⁻¹ := by norm_num
                rw [h41]
                refine add_le_add le_rfl ?_
                calc (4 : ℝ)⁻¹ * Ct (b, p_idx.1, p_idx.2) *
                      normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m G_f)
                    ≤ (4 : ℝ)⁻¹ * Ct (b, p_idx.1, p_idx.2) *
                        (Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) :=
                      mul_le_mul_of_nonneg_left hχ_b (mul_nonneg (by norm_num) (hCt0 _))
                  _ = _ := by ring
      _ ≤ (Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) *
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            ((4 : ℝ)⁻¹ * (∑ p_idx : FormIdx n p q × Fin (2 * n - 1) × FormIdx n p q, Ct p_idx) * Cχ_hi) *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            nsmul_eq_mul, Nat.cast_mul, one_mul]
          refine add_le_add le_rfl ?_
          calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
                  (4 : ℝ)⁻¹ * (Ct (b, p_idx.1, p_idx.2) * Cχ_hi) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))
              ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
                  (4 : ℝ)⁻¹ * (Ct (b, p_idx.1, p_idx.2) * Cχ_hi) *
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                refine Finset.sum_le_sum fun p_idx _ =>
                  mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum
                      (f := fun c : FormIdx n p q => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                      (fun _ _ => normSqH_nonneg _) (Finset.mem_univ p_idx.2))
                    (mul_nonneg (by norm_num) (mul_nonneg (hCt0 _) hCχ_hi0))
            _ = (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (4 : ℝ)⁻¹ * (Ct (b, p_idx.1, p_idx.2) * Cχ_hi)) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ((4 : ℝ)⁻¹ * (∑ p_idx : FormIdx n p q × Fin (2 * n - 1) × FormIdx n p q, Ct p_idx) * Cχ_hi) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hCχ_hi0
                have h1 : (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, Ct (b, p_idx.1, p_idx.2)) =
                    ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, Ct (b, i, c) :=
                  Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => Ct (b, p_idx.1, p_idx.2))
                have h2 : (∑ p_idx : FormIdx n p q × Fin (2 * n - 1) × FormIdx n p q, Ct p_idx) =
                    ∑ b' : FormIdx n p q, ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, Ct (b', i, c) := by
                  rw [Fintype.sum_prod_type (f := fun p_idx : FormIdx n p q × Fin (2 * n - 1) × FormIdx n p q => Ct p_idx)]
                  refine Finset.sum_congr rfl fun b' _ => ?_
                  exact Fintype.sum_prod_type (f := fun q_idx : Fin (2 * n - 1) × FormIdx n p q => Ct (b', q_idx))
                rw [h1, h2]
                exact Finset.single_le_sum (f := fun b' => ∑ i : Fin (2 * n - 1), ∑ c : FormIdx n p q, Ct (b', i, c))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hCt0 _) (Finset.mem_univ b)
  have hb_zero :
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G3 y) ∂volume).re| ≤
        (Fintype.card (FormIdx n p q) : ℝ) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
          ((4 : ℝ)⁻¹ * (∑ p_idx : FormIdx n p q × FormIdx n p q, Cz p_idx) * Cχ_lo) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    have hsp3 := h_sum_split H_zero hHz_cd hHz_cs
    dsimp only [G3]
    rw [hsp3, Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ c : FormIdx n p q,
            |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (H_zero c) y) ∂volume).re|
        ≤ ∑ c : FormIdx n p q,
            (1 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
              (4 : ℝ)⁻¹ * (Cz (b, c) * Cχ_lo) *
                normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
          refine Finset.sum_le_sum fun c _ => ?_
          let G_f : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * G_W c w
          have hGf_cd : ContDiff ℝ ∞ G_f := hχC_cd.mul (hGW c).1
          have hGf_cs : HasCompactSupport G_f := hχC_cs.mul_right
          have hGf_sl := sliceCCInf_of_contDiff_hasCompactSupport hGf_cd hGf_cs
          have hGf_mem : MemLp G_f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            (hGf_cd.continuous.memLp_of_hasCompactSupport hGf_cs : MemLp _ 2 volume).restrict _
          have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport (hGW c).1 (hGW c).2
          have hGW_mem : MemLp (G_W c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hGW c).1.continuous.memLp_of_hasCompactSupport (hGW c).2 : MemLp _ 2 volume).restrict _
          have hb := hCz (b, c) hδ (τ := 1) zero_lt_one hF hF_mem
            (sliceCCInf_of_contDiff_hasCompactSupport (hHz_cd c) (hHz_cs c))
            (((hHz_cd c).continuous.memLp_of_hasCompactSupport (hHz_cs c) : MemLp _ 2 volume).restrict
              (C83.W9.HalfSpaceOpen n))
            hGf_sl hGf_mem fun y hy => by
              dsimp only [H_zero]
              rw [hΦ_eq c y hy]
              simp only [T_tan]
              rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm hGf_sl (fun _ _ => rfl) hy]
              ring
          have hχ_b : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f) ≤
              Cχ_lo * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
            (hCχ_lo hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ_lo0)
          calc |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff (H_zero c) y) ∂volume).re|
              ≤ 1 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                  (4 * 1)⁻¹ * Cz (b, c) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f) := hb
            _ ≤ 1 * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                  (4 : ℝ)⁻¹ * (Cz (b, c) * Cχ_lo) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                have h41 : (4 * (1 : ℝ))⁻¹ = (4 : ℝ)⁻¹ := by norm_num
                rw [h41]
                refine add_le_add le_rfl ?_
                calc (4 : ℝ)⁻¹ * Cz (b, c) *
                      normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f)
                    ≤ (4 : ℝ)⁻¹ * Cz (b, c) *
                        (Cχ_lo * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) :=
                      mul_le_mul_of_nonneg_left hχ_b (mul_nonneg (by norm_num) (hCz0 _))
                  _ = _ := by ring
      _ ≤ (Fintype.card (FormIdx n p q) : ℝ) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            ((4 : ℝ)⁻¹ * (∑ p_idx : FormIdx n p q × FormIdx n p q, Cz p_idx) * Cχ_lo) *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, one_mul]
          refine add_le_add le_rfl ?_
          calc ∑ c : FormIdx n p q,
                  (4 : ℝ)⁻¹ * (Cz (b, c) * Cχ_lo) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))
              ≤ ∑ c : FormIdx n p q,
                  (4 : ℝ)⁻¹ * (Cz (b, c) * Cχ_lo) *
                    ∑ d : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W d)) := by
                refine Finset.sum_le_sum fun c _ =>
                  mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum
                      (f := fun d : FormIdx n p q => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W d)))
                      (fun _ _ => normSqH_nonneg _) (Finset.mem_univ c))
                    (mul_nonneg (by norm_num) (mul_nonneg (hCz0 _) hCχ_lo0))
            _ = (∑ c : FormIdx n p q, (4 : ℝ)⁻¹ * (Cz (b, c) * Cχ_lo)) *
                  ∑ d : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W d)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ((4 : ℝ)⁻¹ * (∑ p_idx : FormIdx n p q × FormIdx n p q, Cz p_idx) * Cχ_lo) *
                  ∑ d : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W d)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hCχ_lo0
                have h2 : (∑ p_idx : FormIdx n p q × FormIdx n p q, Cz p_idx) =
                    ∑ b' : FormIdx n p q, ∑ c : FormIdx n p q, Cz (b', c) :=
                  Fintype.sum_prod_type (f := fun p_idx : FormIdx n p q × FormIdx n p q => Cz p_idx)
                rw [h2]
                exact Finset.single_le_sum (f := fun b' => ∑ c : FormIdx n p q, Cz (b', c))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => hCz0 _) (Finset.mem_univ b)
  have hF_nn := normSqH_nonneg (TangentialBesselOp.tanBesselL2 r_prev δ m F)
  have hG_nn : 0 ≤ ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
    Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have hCLF_le : C_low_F ≤ C_low_res := le_max_left C_low_F C_low_G
  have hCLG_le : C_low_G ≤ C_low_res := le_max_right C_low_F C_low_G
  have hS1 : |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G1 y) ∂volume).re| +
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G2 y) ∂volume).re| +
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G3 y) ∂volume).re| ≤
      τ * ∑ a' : Ideg, normSqH (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a') +
        (((4 * τ)⁻¹ * C_dir_res + C_low_F) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
        C_low_G * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) :=
    (add_le_add (add_le_add hb_dir hb_tan) hb_zero).trans
      (le_of_eq (by dsimp only [C_low_F, C_low_G, DΦ]; ring))
  rw [h_full_eq, Complex.add_re, Complex.add_re]
  have htri : |((∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G1 y) ∂volume).re +
        (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G2 y) ∂volume).re) +
        (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G3 y) ∂volume).re| ≤
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G1 y) ∂volume).re| +
        |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G2 y) ∂volume).re| +
        |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (termDiff G3 y) ∂volume).re| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hS2 : ((4 * τ)⁻¹ * C_dir_res + C_low_F) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
      C_low_G * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) ≤
      ((4 * τ)⁻¹ * C_dir_res + C_low_res) * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
        ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
    have hA : ((4 * τ)⁻¹ * C_dir_res + C_low_F) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) ≤
        ((4 * τ)⁻¹ * C_dir_res + C_low_res) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hCLF_le) hF_nn
    have hB : C_low_G * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) ≤
        ((4 * τ)⁻¹ * C_dir_res + C_low_res) *
          ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
      exact mul_le_mul_of_nonneg_right
        (le_trans hCLG_le (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) hτ.le)) hCdir_nn)))
        hG_nn
    exact (add_le_add hA hB).trans (le_of_eq (mul_add _ _ _).symm)
  exact htri.trans (hS1.trans (add_le_add le_rfl hS2))

private lemma evalFirstOrderOp_pairing_norm_comm_le {n p q : ℕ} (S : C83.W9.Setting n)
    (hq1 : 1 ≤ q) (r_prev r ε : ℝ) (m : ℕ) (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (χtd κtd_fn : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (atd atd_inv : C87.ChartSpace n → ℂ)
    (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    (hatdi_cd : ContDiff ℝ ∞ atd_inv) (hatdi_cs : HasCompactSupport atd_inv)
    (hatd_inv_eq : ∀ y : C87.ChartSpace n, (χtd y : ℂ) * (atd y * atd_inv y) = (χtd y : ℂ))
    {Iout : Type} [Fintype Iout]
    (S_mat : Matrix Iout (FormIdx n p q) ℂ)
    (data : BoundaryCoords.ChartDiffData n p q)
    (hS : 1 ≤ q → data.S1.conjTranspose * data.S1 + data.S2.conjTranspose * data.S2 = 1)
    (D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (hD1T_cd : ∀ i a' b, ContDiff ℝ ∞ (fun y => D1Tantd i y a' b))
    (hD1T_cs : ∀ i a' b, HasCompactSupport (fun y => D1Tantd i y a' b))
    (hD1Z_cd : ∀ a' b, ContDiff ℝ ∞ (fun y => D1Zerotd y a' b))
    (hD1Z_cs : ∀ a' b, HasCompactSupport (fun y => D1Zerotd y a' b))
    (D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (hD2T_cd : ∀ i a'' b, ContDiff ℝ ∞ (fun y => D2Tantd i y a'' b))
    (hD2T_cs : ∀ i a'' b, HasCompactSupport (fun y => D2Tantd i y a'' b))
    (hD2Z_cd : ∀ a'' b, ContDiff ℝ ∞ (fun y => D2Zerotd y a'' b))
    (hD2Z_cs : ∀ a'' b, HasCompactSupport (fun y => D2Zerotd y a'' b)) :
    ∃ C_dir C_low : ℝ, 0 ≤ C_dir ∧ 0 ≤ C_low ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ (F : Iout → C87.ChartSpace n → ℂ)
        (G_Φ G_W G_tot_sch : FormIdx n p q → C87.ChartSpace n → ℂ),
        (∀ a, SliceCCInfOnHalfSpace (F a) ∧ MemLp (F a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
        (∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b)) →
        (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
        (∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b)) →
        (∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m χtd (G_W b) y) →
        (∀ b y, y.2 < 0 → G_tot_sch b y = (κtd_fn y : ℂ) * G_Φ b y) →
        ∀ a : Iout,
          |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
              (∑ b : FormIdx n p q,
                (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
                  T_tan r δ m χtd (fun w => S_mat a b * atd w *
                    BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y)) ∂volume).re| ≤
            τ * (∑ a' : FormIdx n p (q + 1),
                    normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
                  ∑ a'' : FormIdx n p (q - 1),
                    normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
              ((4 * τ)⁻¹ * C_dir + C_low) *
                (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
  have hr_le : r ≤ r_prev + ε := by linarith
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  obtain ⟨Cd1, Cl1, hCd10, hCl10, hrec1⟩ :=
    recover_pairing_piece_le S r_prev r ε m hrp_le hre_le hr_lo hr_hi hε0 hε1
      χtd κtd_fn hχtd_cd hχtd_cs hκ_cd hκ_cs atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs
      data.S1 data.S1.conjTranspose D1Tantd D1Zerotd hD1T_cd hD1T_cs hD1Z_cd hD1Z_cs
  obtain ⟨Cd2, Cl2, hCd20, hCl20, hrec2⟩ :=
    recover_pairing_piece_le S r_prev r ε m hrp_le hre_le hr_lo hr_hi hε0 hε1
      χtd κtd_fn hχtd_cd hχtd_cs hκ_cd hκ_cs atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs
      data.S2 data.S2.conjTranspose D2Tantd D2Zerotd hD2T_cd hD2T_cs hD2Z_cd hD2Z_cs
  let M_outer : Iout → FormIdx n p q → C87.ChartSpace n → ℂ := fun a b y =>
    starRingEnd ℂ (- (S_mat a b * ((χtd y : ℂ) * atd y)))
  have hM_cd : ∀ a b, ContDiff ℝ ∞ (M_outer a b) := fun a b =>
    Complex.conjCLE.contDiff.comp ((contDiff_const.mul (hχC_cd.mul hatd_cd)).neg)
  have hM_cs : ∀ a b, HasCompactSupport (M_outer a b) := fun a b =>
    (((hatd_cs.mul_left).mul_left).neg).comp_left (map_zero (starRingEnd ℂ))
  have hCM_ex : ∀ p_idx : Iout × FormIdx n p q, ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ {f : C87.ChartSpace n → ℂ}, SliceCCInfOnHalfSpace f →
        MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (fun y => M_outer p_idx.1 p_idx.2 y * f y)) ≤
          C * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m f) := fun p_idx =>
    toReal_tanBesselL2_halfSpace_mul_le (hM_cd p_idx.1 p_idx.2) (hM_cs p_idx.1 p_idx.2) r_prev m hrp_le
  choose CM hCM0 hCM using hCM_ex
  let CM_max : ℝ := ∑ p_idx : Iout × FormIdx n p q, CM p_idx + 1
  let Nq : ℝ := max (Fintype.card (FormIdx n p q) : ℝ) 1
  let C_dir_res : ℝ := (2 * Nq ^ 2) * (Cd1 + Cd2) * CM_max
  let C_low_res : ℝ := Nq * (Cl1 + Cl2) * CM_max
  have hNq0 : 0 ≤ Nq := le_trans zero_le_one (le_max_right _ _)
  have hCM_max0 : 0 ≤ CM_max :=
    add_nonneg (Finset.sum_nonneg fun p_idx _ => hCM0 p_idx) zero_le_one
  have hCdir_nn : 0 ≤ C_dir_res :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (add_nonneg hCd10 hCd20)) hCM_max0
  have hClow_nn : 0 ≤ C_low_res :=
    mul_nonneg (mul_nonneg hNq0 (add_nonneg hCl10 hCl20)) hCM_max0
  refine ⟨C_dir_res, C_low_res, hCdir_nn, hClow_nn,
    fun {δ} hδ {τ} hτ F G_Φ G_W G_tot_sch hF hGΦ hGW hGt hΦ_eq hGt_eq a => ?_⟩
  let H_open : Set (C87.ChartSpace n) := {w | w.2 < 0}
  have hH_open : IsOpen H_open := isOpen_lt continuous_snd continuous_const
  let rem1 : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
    (data.S1.conjTranspose.mulVec (fun a' =>
      evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a' w -
      (∑ i : Fin (2 * n - 1), (D1Tantd i w).mulVec (fun c =>
        BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a') -
      (D1Zerotd w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a')) b
  let rem2 : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
    (data.S2.conjTranspose.mulVec (fun a'' =>
      evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a'' w -
      (∑ i : Fin (2 * n - 1), (D2Tantd i w).mulVec (fun c =>
        BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) a'') -
      (D2Zerotd w).mulVec (fun c => (κtd_fn w : ℂ) * G_Φ c w) a'')) b
  have hr1_eq : ∀ b, rem1 b = fun w => ∑ a' : FormIdx n p (q + 1), data.S1.conjTranspose b a' *
      (atd w * ∑ c : FormIdx n p q, data.S1 a' c *
        BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) := fun b => by
    ext w
    simp only [rem1, evalFirstOrderOp, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a' _ => congrArg (data.S1.conjTranspose b a' * ·) ?_
    rw [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  have hr2_eq : ∀ b, rem2 b = fun w => ∑ a'' : FormIdx n p (q - 1), data.S2.conjTranspose b a'' *
      (atd w * ∑ c : FormIdx n p q, data.S2 a'' c *
        BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ) * G_Φ c z) w) := fun b => by
    ext w
    simp only [rem2, evalFirstOrderOp, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun a'' _ => congrArg (data.S2.conjTranspose b a'' * ·) ?_
    rw [sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  have hrem_cd : ∀ b, ContDiff ℝ ∞ (rem1 b) ∧ ContDiff ℝ ∞ (rem2 b) := fun b => by
    have hv : ∀ c, ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ) * G_Φ c z) := fun c => hκC_cd.mul (hGΦ c).1
    rw [hr1_eq b, hr2_eq b]
    constructor
    · refine ContDiff.sum fun a' _ => contDiff_const.mul (hatd_cd.mul
        (ContDiff.sum fun c _ => contDiff_const.mul
          (((hv c).fderiv_right (by simp)).clm_apply contDiff_const)))
    · refine ContDiff.sum fun a'' _ => contDiff_const.mul (hatd_cd.mul
        (ContDiff.sum fun c _ => contDiff_const.mul
          (((hv c).fderiv_right (by simp)).clm_apply contDiff_const)))
  have hrem_cs : ∀ b, HasCompactSupport (rem1 b) ∧ HasCompactSupport (rem2 b) := fun b => by
    rw [hr1_eq b, hr2_eq b]
    constructor
    · refine hasCompactSupport_sum fun a' _ => (hatd_cs.mul_right).mul_left
    · refine hasCompactSupport_sum fun a'' _ => (hatd_cs.mul_right).mul_left
  have hrem_eq : ∀ b w, w.2 < 0 →
      atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w = rem1 b w + rem2 b w := fun b w hw => by
    have hev : G_tot_sch b =ᶠ[𝓝 w] fun z => (κtd_fn z : ℂ) * G_Φ b z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hw, hGt_eq b⟩
    have hnd : BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w =
        BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ) * G_Φ b z) w := by
      change (fderiv ℝ (G_tot_sch b) w) (C87.chartBasisVec n (C87.chartNormalIdx S.hn)) =
        (fderiv ℝ (fun z => (κtd_fn z : ℂ) * G_Φ b z) w) (C87.chartBasisVec n (C87.chartNormalIdx S.hn))
      rw [hev.fderiv_eq]
    rw [hnd]
    exact evalFirstOrderOp_recover_normal S hq1 atd data hS D1Tantd D1Zerotd D2Tantd D2Zerotd
      (fun c z => (κtd_fn z : ℂ) * G_Φ c z) b w
  have hint_b : ∀ b : FormIdx n p q, IntegrableOn (fun y => F a y * starRingEnd ℂ
      (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
        T_tan r δ m χtd (fun w => S_mat a b * atd w *
          BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y))
      (C83.W9.HalfSpaceOpen n) volume := fun b => by
    have hnd_cd : ContDiff ℝ ∞ (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) :=
      ((hGt b).1.fderiv_right (by simp)).clm_apply contDiff_const
    have hnd_cs : HasCompactSupport (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) :=
      HasCompactSupport.of_support_subset_isCompact (hGt b).2.isCompact fun w hw => by
        by_contra hnot
        have hev0 : G_tot_sch b =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport (G_tot_sch b))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
              fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
        exact hw (by simp [BoundaryCoords.chartNormDeriv, C87.partialChart, hev0.fderiv_eq])
    have hm1 : MemLp (fun w => (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs
        ((hnd_cd.continuous.memLp_of_hasCompactSupport hnd_cs : MemLp _ 2 volume).restrict _)
    have hm2 : MemLp (fun w => (χtd w : ℂ) * (S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (memLp_mul_bounded (contDiff_const.mul hatd_cd) hatd_cs.mul_left hm1).ae_eq
        (Filter.Eventually.of_forall fun w => by ring)
    have ht1 := memLp_mul_bounded ((contDiff_const (c := S_mat a b)).mul hatd_cd) hatd_cs.mul_left
      (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm1).1)
    have ht2 := memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm2).1
    exact (hF a).2.integrable_mul ((ht1.sub ht2).star.ae_eq (Filter.Eventually.of_forall fun _ => by simp only [Pi.star_apply, Pi.sub_apply, Complex.star_def, T_tan, map_sub, map_mul, Complex.conj_ofReal]))
  have hsum_int :
      (∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
          (∑ b : FormIdx n p q,
            (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
              T_tan r δ m χtd (fun w => S_mat a b * atd w *
                BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y)) ∂volume) =
      ∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
          (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
            T_tan r δ m χtd (fun w => S_mat a b * atd w *
              BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y) ∂volume := by
    simp_rw [map_sum, Finset.mul_sum]
    exact integral_finsetSum Finset.univ fun b _ => hint_b b
  rw [hsum_int, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let τ' : ℝ := τ / (2 * Nq)
  have hτ' : 0 < τ' := div_pos hτ (by positivity)
  have hper_b : ∀ b : FormIdx n p q,
      |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
          (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
            T_tan r δ m χtd (fun w => S_mat a b * atd w *
              BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y) ∂volume).re| ≤
        τ' * (∑ a' : FormIdx n p (q + 1),
                normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
              ∑ a'' : FormIdx n p (q - 1),
                normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
          ((4 * τ')⁻¹ * (Cd1 + Cd2) + (Cl1 + Cl2)) * CM_max *
            (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
    intro b
    let F_ab : C87.ChartSpace n → ℂ := fun y => M_outer a b y * F a y
    have hFab_sl : SliceCCInfOnHalfSpace F_ab := sliceCCInf_mul_contDiff (hM_cd a b) (hF a).1
    have hFab_mem : MemLp F_ab 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded (hM_cd a b) (hM_cs a b) (hF a).2
    have hFab_b : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) ≤
        CM (a, b) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) :=
      hCM (a, b) hδ (hF a).1 (hF a).2
    let termDiff : (C87.ChartSpace n → ℂ) → C87.ChartSpace n → ℂ := fun G y =>
      atd_inv y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G w) y -
        TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) * G w)) y
    have hcongr_b :
        (∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
            (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
              T_tan r δ m χtd (fun w => S_mat a b * atd w *
                BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y) ∂volume) =
        (∫ y in C83.W9.HalfSpaceOpen n, F_ab y * starRingEnd ℂ (termDiff (rem1 b) y) ∂volume) +
          (∫ y in C83.W9.HalfSpaceOpen n, F_ab y * starRingEnd ℂ (termDiff (rem2 b) y) ∂volume) := by
      have hi : ∀ G, ContDiff ℝ ∞ G → HasCompactSupport G →
          IntegrableOn (fun y => F_ab y * starRingEnd ℂ (termDiff G y)) (C83.W9.HalfSpaceOpen n) volume :=
        fun G hG_cd hG_cs => by
          have hG_mem : MemLp (fun w => (χtd w : ℂ) * G w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs ((hG_cd.continuous.memLp_of_hasCompactSupport hG_cs : MemLp _ 2 volume).restrict _)
          have haG_mem : MemLp (fun w => atd_inv w * ((χtd w : ℂ) * G w)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hatdi_cd hatdi_cs hG_mem
          have ht1 := memLp_mul_bounded hatdi_cd hatdi_cs (memLp_tanBesselL2_halfSpace r m hm hδ hG_mem).1
          have ht2 := (memLp_tanBesselL2_halfSpace r m hm hδ haG_mem).1
          exact hFab_mem.integrable_mul ((ht1.sub ht2).star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [termDiff]))
      rw [← integral_add (hi (rem1 b) (hrem_cd b).1 (hrem_cs b).1) (hi (rem2 b) (hrem_cd b).2 (hrem_cs b).2)]
      refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
      have hT1 : T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y =
          (χtd y : ℂ) * (TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) * rem1 b w)) y +
            TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) * rem2 b w)) y) := by
        have hsum_sl1 := sliceCCInf_of_contDiff_hasCompactSupport
          (hatdi_cd.mul (hχC_cd.mul (hrem_cd b).1)) (hatdi_cs.mul_right)
        have hsum_sl2 := sliceCCInf_of_contDiff_hasCompactSupport
          (hatdi_cd.mul (hχC_cd.mul (hrem_cd b).2)) (hatdi_cs.mul_right)
        have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
            (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w =
              atd_inv w * ((χtd w : ℂ) * rem1 b w) + atd_inv w * ((χtd w : ℂ) * rem2 b w) := fun w hw => by
          have h1 := hrem_eq b w hw
          have h2 := hatd_inv_eq w
          calc (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w
              = ((χtd w : ℂ) * (atd w * atd_inv w)) * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w := by rw [h2]
            _ = atd_inv w * ((χtd w : ℂ) * (atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w)) := by ring
            _ = atd_inv w * ((χtd w : ℂ) * (rem1 b w + rem2 b w)) := by rw [h1]
            _ = _ := by ring
        dsimp only [T_tan]
        rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm (sliceCCInf_add hsum_sl1 hsum_sl2) heq_w hy,
          tanBesselL2_add_halfSpace r δ m hδ hm hsum_sl1 hsum_sl2 hy]
      have hT2 : T_tan r δ m χtd (fun w => S_mat a b * atd w *
            BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y =
          S_mat a b * (χtd y : ℂ) * (TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * rem1 b w) y +
            TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * rem2 b w) y) := by
        have hsum_sl1 := sliceCCInf_of_contDiff_hasCompactSupport
          (hχC_cd.mul (hrem_cd b).1) hχC_cs.mul_right
        have hsum_sl2 := sliceCCInf_of_contDiff_hasCompactSupport
          (hχC_cd.mul (hrem_cd b).2) hχC_cs.mul_right
        have heq_w1 : ∀ w : C87.ChartSpace n, w.2 < 0 →
            (χtd w : ℂ) * (S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) =
              S_mat a b * ((χtd w : ℂ) * rem1 b w + (χtd w : ℂ) * rem2 b w) := fun w hw => by
          rw [mul_assoc (S_mat a b), hrem_eq b w hw]; ring
        dsimp only [T_tan]
        rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm
            (sliceCCInf_const_mul _ (sliceCCInf_add hsum_sl1 hsum_sl2)) heq_w1 hy,
          tanBesselL2_const_mul_halfSpace r δ m hδ hm _ (sliceCCInf_add hsum_sl1 hsum_sl2) hy,
          tanBesselL2_add_halfSpace r δ m hδ hm hsum_sl1 hsum_sl2 hy]
        ring
      rw [hT1, hT2]
      have hdiff_eq :
          S_mat a b * atd y * ((χtd y : ℂ) *
              (TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) * rem1 b w)) y +
               TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) * rem2 b w)) y)) -
            S_mat a b * (χtd y : ℂ) *
              (TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * rem1 b w) y +
               TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * rem2 b w) y) =
          -(S_mat a b * ((χtd y : ℂ) * atd y)) * (termDiff (rem1 b) y + termDiff (rem2 b) y) := by
        have h1 : ∀ z1 z2 : ℂ,
            S_mat a b * atd y * ((χtd y : ℂ) * z2) - S_mat a b * (χtd y : ℂ) * z1 =
              -(S_mat a b * ((χtd y : ℂ) * atd y)) * (atd_inv y * z1 - z2) := fun z1 z2 => by
          calc S_mat a b * atd y * ((χtd y : ℂ) * z2) - S_mat a b * (χtd y : ℂ) * z1
              = S_mat a b * atd y * ((χtd y : ℂ) * z2) - (S_mat a b * ((χtd y : ℂ) * (atd y * atd_inv y))) * z1 := by
                rw [hatd_inv_eq y]
            _ = _ := by ring
        dsimp only [termDiff]
        have := h1
          (TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * rem1 b w) y +
            TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * rem2 b w) y)
          (TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) * rem1 b w)) y +
            TangentialBesselOp.tanBesselL2 r δ m (fun w => atd_inv w * ((χtd w : ℂ) * rem2 b w)) y)
        rw [this]
        ring
      rw [hdiff_eq]
      dsimp only [F_ab, M_outer]
      simp only [map_mul, map_add]
      ring
    rw [hcongr_b, Complex.add_re]
    have hb1 := hrec1 hδ hτ' F_ab G_Φ G_W hFab_sl hFab_mem hGΦ hGW hΦ_eq b
    have hb2 := hrec2 hδ hτ' F_ab G_Φ G_W hFab_sl hFab_mem hGΦ hGW hΦ_eq b
    have hCM_le : CM (a, b) ≤ CM_max :=
      (Finset.single_le_sum (f := fun p_idx : Iout × FormIdx n p q => CM p_idx)
        (fun _ _ => hCM0 _) (Finset.mem_univ (a, b))).trans (le_add_of_nonneg_right zero_le_one)
    have h1_le_CM : 1 ≤ CM_max :=
      le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => hCM0 _)
    have hsum_cmp :
        normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) +
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) ≤
          CM_max * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
      have hF_le : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) ≤
          CM_max * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) :=
        hFab_b.trans (mul_le_mul_of_nonneg_right hCM_le (normSqH_nonneg _))
      have hG_nonneg : 0 ≤ ∑ c : FormIdx n p q,
          normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
        Finset.sum_nonneg fun _ _ => normSqH_nonneg _
      rw [mul_add]
      exact add_le_add hF_le (le_mul_of_one_le_left hG_nonneg h1_le_CM)
    have hcoef_nonneg : 0 ≤ (4 * τ')⁻¹ * (Cd1 + Cd2) + (Cl1 + Cl2) :=
      add_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) hτ'.le)) (add_nonneg hCd10 hCd20))
        (add_nonneg hCl10 hCl20)
    calc |(∫ y in C83.W9.HalfSpaceOpen n, F_ab y * starRingEnd ℂ (termDiff (rem1 b) y) ∂volume).re +
            (∫ y in C83.W9.HalfSpaceOpen n, F_ab y * starRingEnd ℂ (termDiff (rem2 b) y) ∂volume).re|
        ≤ |(∫ y in C83.W9.HalfSpaceOpen n, F_ab y * starRingEnd ℂ (termDiff (rem1 b) y) ∂volume).re| +
            |(∫ y in C83.W9.HalfSpaceOpen n, F_ab y * starRingEnd ℂ (termDiff (rem2 b) y) ∂volume).re| :=
          abs_add_le _ _
      _ ≤ (τ' * ∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
            ((4 * τ')⁻¹ * Cd1 + Cl1) *
              (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) +
                ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) +
          (τ' * ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'') +
            ((4 * τ')⁻¹ * Cd2 + Cl2) *
              (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) +
                ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) :=
          add_le_add hb1 hb2
      _ ≤ τ' * (∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
              ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
            ((4 * τ')⁻¹ * (Cd1 + Cd2) + (Cl1 + Cl2)) * CM_max *
              (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
                ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
          have hadd_eq :
              (τ' * ∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
                ((4 * τ')⁻¹ * Cd1 + Cl1) *
                  (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) +
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) +
              (τ' * ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'') +
                ((4 * τ')⁻¹ * Cd2 + Cl2) *
                  (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) +
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) =
              τ' * (∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
                ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
              ((4 * τ')⁻¹ * (Cd1 + Cd2) + (Cl1 + Cl2)) *
                (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) +
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
            rw [add_add_add_comm, ← mul_add, ← add_mul]
            exact congrArg (_ + ·) (congrArg (· * _) (by ring))
          have hmul : ((4 * τ')⁻¹ * (Cd1 + Cd2) + (Cl1 + Cl2)) *
                (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_ab) +
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) ≤
              ((4 * τ')⁻¹ * (Cd1 + Cd2) + (Cl1 + Cl2)) * CM_max *
                (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hsum_cmp hcoef_nonneg
          rw [hadd_eq]
          exact add_le_add le_rfl hmul
  have hτ'_eq : (4 * τ')⁻¹ = (4 * τ)⁻¹ * (2 * Nq) := by
    dsimp only [τ']
    have hNq_pos : (0 : ℝ) < Nq := lt_max_of_lt_right zero_lt_one
    field_simp [hτ.ne', hNq_pos.ne']
  have hsum_b :
      ∑ b : FormIdx n p q, |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
          (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
            T_tan r δ m χtd (fun w => S_mat a b * atd w *
              BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y) ∂volume).re| ≤
        ∑ b : FormIdx n p q,
          (τ' * (∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
              ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
            ((4 * τ')⁻¹ * (Cd1 + Cd2) + (Cl1 + Cl2)) * CM_max *
              (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
                ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) :=
    Finset.sum_le_sum fun b _ => hper_b b
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_b
  refine hsum_b.trans ?_
  have hcard_le : (Fintype.card (FormIdx n p q) : ℝ) ≤ Nq := le_max_left _ _
  have hNq_pos : (0 : ℝ) < Nq := lt_max_of_lt_right zero_lt_one
  have hD_nonneg : 0 ≤ ∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
      ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'') :=
    add_nonneg (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
      (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
  have hFG_nonneg : 0 ≤ normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
      ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
    add_nonneg (normSqH_nonneg _) (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
  have hterm1 : (Fintype.card (FormIdx n p q) : ℝ) * τ' ≤ τ := by
    dsimp only [τ']
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (mul_pos (by norm_num) hNq_pos)).mpr
      ((mul_le_mul_of_nonneg_right (hcard_le.trans (le_mul_of_one_le_left hNq0 (by norm_num : (1 : ℝ) ≤ 2))) hτ.le).trans (le_of_eq (mul_comm _ _)))
  have hterm2 : (Fintype.card (FormIdx n p q) : ℝ) * (((4 * τ')⁻¹ * (Cd1 + Cd2) + (Cl1 + Cl2)) * CM_max) ≤
      (4 * τ)⁻¹ * C_dir_res + C_low_res := by
    rw [hτ'_eq]
    dsimp only [C_dir_res, C_low_res]
    have hinv0 : (0 : ℝ) ≤ (4 * τ)⁻¹ := inv_nonneg.mpr (mul_nonneg (by norm_num) hτ.le)
    have hsq : (Fintype.card (FormIdx n p q) : ℝ) * (2 * Nq) ≤ 2 * Nq ^ 2 := by
      calc (Fintype.card (FormIdx n p q) : ℝ) * (2 * Nq)
          ≤ Nq * (2 * Nq) := mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by norm_num) hNq0)
        _ = 2 * Nq ^ 2 := by ring
    have hA : (Fintype.card (FormIdx n p q) : ℝ) * ((4 * τ)⁻¹ * (2 * Nq) * (Cd1 + Cd2) * CM_max) ≤
        (4 * τ)⁻¹ * ((2 * Nq ^ 2) * (Cd1 + Cd2) * CM_max) := by
      calc (Fintype.card (FormIdx n p q) : ℝ) * ((4 * τ)⁻¹ * (2 * Nq) * (Cd1 + Cd2) * CM_max)
          = ((4 * τ)⁻¹ * ((Fintype.card (FormIdx n p q) : ℝ) * (2 * Nq))) * ((Cd1 + Cd2) * CM_max) := by ring
        _ ≤ ((4 * τ)⁻¹ * (2 * Nq ^ 2)) * ((Cd1 + Cd2) * CM_max) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hinv0)
              (mul_nonneg (add_nonneg hCd10 hCd20) hCM_max0)
        _ = _ := by ring
    have hB : (Fintype.card (FormIdx n p q) : ℝ) * ((Cl1 + Cl2) * CM_max) ≤ Nq * (Cl1 + Cl2) * CM_max := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hcard_le (add_nonneg hCl10 hCl20)) hCM_max0
    have hre : (Fintype.card (FormIdx n p q) : ℝ) * (((4 * τ)⁻¹ * (2 * Nq) * (Cd1 + Cd2) + (Cl1 + Cl2)) * CM_max) =
        (Fintype.card (FormIdx n p q) : ℝ) * ((4 * τ)⁻¹ * (2 * Nq) * (Cd1 + Cd2) * CM_max) +
          (Fintype.card (FormIdx n p q) : ℝ) * ((Cl1 + Cl2) * CM_max) := by ring
    rw [hre]
    exact add_le_add hA hB
  have h1 := mul_le_mul_of_nonneg_right hterm1 hD_nonneg
  rw [mul_assoc] at h1
  have h2 := mul_le_mul_of_nonneg_right hterm2 hFG_nonneg
  rw [mul_assoc] at h2
  exact (le_of_eq (mul_add _ _ _)).trans (add_le_add h1 h2)

private lemma evalFirstOrderOp_pairing_tan_zero_comm_le {n p q : ℕ} (S : C83.W9.Setting n)
    (r_prev r ε : ℝ) (m : ℕ) (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    (χtd κtd_fn : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (atd : C87.ChartSpace n → ℂ) (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    {Iout : Type} [Fintype Iout]
    (S_mat : Matrix Iout (FormIdx n p q) ℂ)
    (DTantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (DZerotd : C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (hDT_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => DTantd i y a b))
    (hDT_cs : ∀ i a b, HasCompactSupport (fun y => DTantd i y a b))
    (hDZ_cd : ∀ a b, ContDiff ℝ ∞ (fun y => DZerotd y a b))
    (hDZ_cs : ∀ a b, HasCompactSupport (fun y => DZerotd y a b)) :
    ∃ C_low : ℝ, 0 ≤ C_low ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ (F : Iout → C87.ChartSpace n → ℂ)
        (G_Φ G_W G_tot_sch T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ),
        (∀ a, SliceCCInfOnHalfSpace (F a) ∧ MemLp (F a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
        (∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b)) →
        (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
        (∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b)) →
        (∀ b, ContDiff ℝ ∞ (T_Gtot b) ∧ HasCompactSupport (T_Gtot b)) →
        (∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m χtd (G_W b) y) →
        (∀ b y, y.2 < 0 → G_tot_sch b y = (κtd_fn y : ℂ) * G_Φ b y) →
        (∀ b y, y.2 < 0 → T_Gtot b y = T_tan r δ m χtd (G_tot_sch b) y) →
        ∀ a : Iout,
          |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
              ((∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
                  DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
                    T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) +
                (∑ b : FormIdx n p q, (S_mat a b * atd y) *
                  (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
                    T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) +
                (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
                  (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
                    T_tan r δ m χtd (fun w => DTantd i w a b *
                      BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) +
                (∑ b : FormIdx n p q,
                  (DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
                    T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y))) ∂volume).re| ≤
            C_low *
              (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
                ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
  have hr_le : r ≤ r_prev + ε := by linarith
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  have htot1_le : r + (r - 1 - r_prev) ≤ (2 * m : ℝ) := by linarith
  have htot2_le : r + (r - r_prev) ≤ (2 * m : ℝ) := by linarith
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  let dχ : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i =>
    BoundaryCoords.chartTanDeriv i (fun z => (χtd z : ℂ))
  have hdχ_cd : ∀ i, ContDiff ℝ ∞ (dχ i) := fun i =>
    (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  let dκ_tan : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i =>
    BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ))
  have hdκt_cd : ∀ i, ContDiff ℝ ∞ (dκ_tan i) := fun i =>
    (hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hp_tan_ex : ∀ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q,
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {δ : ℝ}, 0 < δ →
        ∀ {F G_tot_sch G_W : C87.ChartSpace n → ℂ},
          SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          ContDiff ℝ ∞ G_tot_sch → HasCompactSupport G_tot_sch →
          ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
          (∀ y : C87.ChartSpace n, y.2 < 0 →
            G_tot_sch y = ((κtd_fn y : ℂ) * (χtd y : ℂ)) *
              TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W z) y) →
          |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (DTantd p_idx.1 y p_idx.2.1 p_idx.2.2 *
              (BoundaryCoords.chartTanDeriv p_idx.1 (T_tan r δ m χtd G_tot_sch) y -
                T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 G_tot_sch) y)) ∂volume).re| ≤
            C₁ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
              C₂ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) := fun p_idx =>
    pairing_partialChart_comm_Gtot_le r_prev r ε m hrp_le hre_le hr_lo hr_hi χtd κtd_fn
      hχtd_cd hχtd_cs hκ_cd hκ_cs ⟨p_idx.1.1, by have := p_idx.1.isLt; omega⟩
      (fun y => DTantd p_idx.1 y p_idx.2.1 p_idx.2.2) (hDT_cd _ _ _) (hDT_cs _ _ _)
  choose C1t C2t hC1t0 hC2t0 hpt using hp_tan_ex
  have hp_norm_ex : ∀ p_idx : Iout × FormIdx n p q,
      ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {δ : ℝ}, 0 < δ →
        ∀ {F G_tot_sch G_W : C87.ChartSpace n → ℂ},
          SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          ContDiff ℝ ∞ G_tot_sch → HasCompactSupport G_tot_sch →
          ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
          (∀ y : C87.ChartSpace n, y.2 < 0 →
            G_tot_sch y = ((κtd_fn y : ℂ) * (χtd y : ℂ)) *
              TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W z) y) →
          |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ ((S_mat p_idx.1 p_idx.2 * atd y) *
              (BoundaryCoords.chartNormDeriv S.hn (T_tan r δ m χtd G_tot_sch) y -
                T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn G_tot_sch) y)) ∂volume).re| ≤
            C₁ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
              C₂ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) := fun p_idx =>
    pairing_partialChart_comm_Gtot_le r_prev r ε m hrp_le hre_le hr_lo hr_hi χtd κtd_fn
      hχtd_cd hχtd_cs hκ_cd hκ_cs (C87.chartNormalIdx S.hn)
      (fun y => S_mat p_idx.1 p_idx.2 * atd y) (contDiff_const.mul hatd_cd) hatd_cs.mul_left
  choose C1n C2n hC1n0 hC2n0 hpn using hp_norm_ex
  have hct_ex : ∀ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
        ∀ {F G_tot G_f : C87.ChartSpace n → ℂ},
          SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          SliceCCInfOnHalfSpace G_tot → MemLp G_tot 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          ContDiff ℝ ∞ G_f → HasCompactSupport G_f →
          (∀ y : C87.ChartSpace n, y.2 < 0 →
            G_tot y = ((χtd y : ℂ) * (dκ_tan p_idx.1 y * (χtd y : ℂ) + (κtd_fn y : ℂ) * dχ p_idx.1 y)) *
                TangentialBesselOp.tanBesselL2 r δ m G_f y +
              ((χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ))) *
                TangentialBesselOp.tanBesselL2 r δ m (BoundaryCoords.chartTanDeriv p_idx.1 G_f) y) →
            |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
                (DTantd p_idx.1 y p_idx.2.1 p_idx.2.2 * TangentialBesselOp.tanBesselL2 r δ m G_tot y -
                  TangentialBesselOp.tanBesselL2 r δ m (fun w => DTantd p_idx.1 w p_idx.2.1 p_idx.2.2 * G_tot w) y)
                ∂volume).re| ≤
              τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m G_f) := fun p_idx =>
    toReal_inner_halfSpace_ratio_comm_chartTanDeriv_split r_prev r r m hrp_le hm hm htot2_le p_idx.1
      (fun y => DTantd p_idx.1 y p_idx.2.1 p_idx.2.2)
      (fun y => (χtd y : ℂ) * (dκ_tan p_idx.1 y * (χtd y : ℂ) + (κtd_fn y : ℂ) * dχ p_idx.1 y))
      (fun y => (χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ)))
      (hDT_cd _ _ _) (hDT_cs _ _ _)
      (hχC_cd.mul (((hdκt_cd _).mul hχC_cd).add (hκC_cd.mul (hdχ_cd _)))) hχC_cs.mul_right
      (hχC_cd.mul (hκC_cd.mul hχC_cd)) hχC_cs.mul_right
  choose Cct hCct0 hct using hct_ex
  have hcz_ex : ∀ p_idx : Iout × FormIdx n p q,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
        ∀ {F G f : C87.ChartSpace n → ℂ},
          SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
          (∀ y : C87.ChartSpace n, y.2 < 0 →
            G y = ((χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ))) * TangentialBesselOp.tanBesselL2 r δ m f y) →
            |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
                (DZerotd y p_idx.1 p_idx.2 * TangentialBesselOp.tanBesselL2 r δ m G y -
                  TangentialBesselOp.tanBesselL2 r δ m (fun w => DZerotd w p_idx.1 p_idx.2 * G w) y) ∂volume).re| ≤
              τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
                (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m f) := fun p_idx =>
    toReal_inner_halfSpace_ratio_comm_tanBessel r_prev r r m hrp_le hm hm htot1_le
      (fun y => DZerotd y p_idx.1 p_idx.2) (fun y => (χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ)))
      (hDZ_cd _ _) (hDZ_cs _ _) (hχC_cd.mul (hκC_cd.mul hχC_cd)) hχC_cs.mul_right
  choose Ccz hCcz0 hcz using hcz_ex
  obtain ⟨Cχ_rp, hCχ_rp0, hCχ_rp⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs r_prev m hrp_le
  obtain ⟨Cχ_hi, hCχ_hi0, hCχ_hi⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs (r + (r - r_prev)) m htot2_le
  obtain ⟨Cχ_lo, hCχ_lo0, hCχ_lo⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs (r + (r - 1 - r_prev)) m htot1_le
  let C_F : ℝ :=
    (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C1t p_idx) +
    (∑ p_idx : Iout × FormIdx n p q, C1n p_idx) +
    ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) +
      (Fintype.card (FormIdx n p q) : ℝ)) * Cχ_rp
  let C_G : ℝ :=
    (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C2t p_idx) +
    (∑ p_idx : Iout × FormIdx n p q, C2n p_idx) +
    (4 : ℝ)⁻¹ * ((∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cct p_idx) * Cχ_hi +
      (∑ p_idx : Iout × FormIdx n p q, Ccz p_idx) * Cχ_lo)
  have hCF0 : 0 ≤ C_F :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hC1t0 _) (Finset.sum_nonneg fun _ _ => hC1n0 _)) (by positivity)
  refine ⟨max C_F C_G, le_max_of_le_left hCF0,
    fun {δ} hδ F G_Φ G_W G_tot_sch T_Gtot hF hGΦ hGW hGt hT hΦ_eq hGt_eq hT_eq a => ?_⟩
  let H_open : Set (C87.ChartSpace n) := {w | w.2 < 0}
  have hH_open : IsOpen H_open := isOpen_lt continuous_snd continuous_const
  let Fχ : C87.ChartSpace n → ℂ := fun y => (χtd y : ℂ) * F a y
  have hFχ_sl : SliceCCInfOnHalfSpace Fχ := sliceCCInf_mul_contDiff hχC_cd (hF a).1
  have hFχ_mem : MemLp Fχ 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hχC_cd hχC_cs (hF a).2
  have hFχ_b : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m Fχ) ≤
      Cχ_rp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) :=
    hCχ_rp hδ (hF a).1 (hF a).2
  have hcd_p : ∀ μ (G : C87.ChartSpace n → ℂ), ContDiff ℝ ∞ G → HasCompactSupport G →
      ContDiff ℝ ∞ (C87.partialChart μ G) ∧ HasCompactSupport (C87.partialChart μ G) :=
    fun μ G hG_cd hG_cs =>
      ⟨(hG_cd.fderiv_right (by simp)).clm_apply contDiff_const,
        HasCompactSupport.of_support_subset_isCompact hG_cs.isCompact fun w hw => by
          by_contra hnot
          have hev0 : G =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport G)ᶜ, (isClosed_tsupport G).isOpen_compl.mem_nhds hnot,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
          exact hw (by simp [C87.partialChart, hev0.fderiv_eq])⟩
  have heq_p_T : ∀ μ (b : FormIdx n p q) {y : C87.ChartSpace n}, y.2 < 0 →
      C87.partialChart μ (T_Gtot b) y = C87.partialChart μ (T_tan r δ m χtd (G_tot_sch b)) y :=
    fun μ b {y} hy => by
      have hev : T_Gtot b =ᶠ[𝓝 y] T_tan r δ m χtd (G_tot_sch b) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, hT_eq b⟩
      change (fderiv ℝ (T_Gtot b) y) (C87.chartBasisVec n μ) =
        (fderiv ℝ (T_tan r δ m χtd (G_tot_sch b)) y) (C87.chartBasisVec n μ)
      rw [hev.fderiv_eq]
  have hp_gt_eq : ∀ b y, y.2 < 0 → G_tot_sch b y =
      ((κtd_fn y : ℂ) * (χtd y : ℂ)) * TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W b z) y :=
    fun b y hy => by
      rw [hGt_eq b y hy, hΦ_eq b y hy]
      simp only [T_tan]; ring
  let q1 : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx y =>
    DTantd p_idx.1 y a p_idx.2 * (BoundaryCoords.chartTanDeriv p_idx.1 (T_Gtot p_idx.2) y -
      T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2)) y)
  let q2 : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y =>
    (S_mat a b * atd y) * (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
      T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)
  let q3 : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx y =>
    DTantd p_idx.1 y a p_idx.2 * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2)) y -
      T_tan r δ m χtd (fun w => DTantd p_idx.1 w a p_idx.2 *
        BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) w) y
  let q4 : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y =>
    DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
      T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y
  have hi_q1 : ∀ p_idx, IntegrableOn (fun y => F a y * starRingEnd ℂ (q1 p_idx y))
      (C83.W9.HalfSpaceOpen n) volume := fun p_idx => by
    have hpd := hcd_p ⟨p_idx.1.1, by have := p_idx.1.isLt; omega⟩ _ (hGt p_idx.2).1 (hGt p_idx.2).2
    have hmT : MemLp (BoundaryCoords.chartTanDeriv p_idx.1 (T_Gtot p_idx.2)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hcd_p ⟨p_idx.1.1, by have := p_idx.1.isLt; omega⟩ _ (hT p_idx.2).1 (hT p_idx.2).2).1.continuous.memLp_of_hasCompactSupport
        (hcd_p ⟨p_idx.1.1, by have := p_idx.1.isLt; omega⟩ _ (hT p_idx.2).1 (hT p_idx.2).2).2 : MemLp _ 2 volume).restrict _
    have hm2 : MemLp (fun w => (χtd w : ℂ) * BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) w) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs ((hpd.1.continuous.memLp_of_hasCompactSupport hpd.2 : MemLp _ 2 volume).restrict _)
    have ht := memLp_mul_bounded (hDT_cd p_idx.1 a p_idx.2) (hDT_cs p_idx.1 a p_idx.2)
      (hmT.sub (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm2).1))
    exact (hF a).2.integrable_mul (ht.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [q1, T_tan]))
  have hi_q2 : ∀ b, IntegrableOn (fun y => F a y * starRingEnd ℂ (q2 b y))
      (C83.W9.HalfSpaceOpen n) volume := fun b => by
    have hpd := hcd_p (C87.chartNormalIdx S.hn) _ (hGt b).1 (hGt b).2
    have hmT : MemLp (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hcd_p (C87.chartNormalIdx S.hn) _ (hT b).1 (hT b).2).1.continuous.memLp_of_hasCompactSupport
        (hcd_p (C87.chartNormalIdx S.hn) _ (hT b).1 (hT b).2).2 : MemLp _ 2 volume).restrict _
    have hm2 : MemLp (fun w => (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs ((hpd.1.continuous.memLp_of_hasCompactSupport hpd.2 : MemLp _ 2 volume).restrict _)
    have ht : MemLp (fun y => (S_mat a b * atd y) *
          (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
            (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
              (fun w => (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y))
        2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded (contDiff_const.mul hatd_cd) hatd_cs.mul_left
        (hmT.sub (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm2).1))
    exact (hF a).2.integrable_mul (ht.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [q2, T_tan]))
  have hi_q3 : ∀ p_idx, IntegrableOn (fun y => F a y * starRingEnd ℂ (q3 p_idx y))
      (C83.W9.HalfSpaceOpen n) volume := fun p_idx => by
    have hpd := hcd_p ⟨p_idx.1.1, by have := p_idx.1.isLt; omega⟩ _ (hGt p_idx.2).1 (hGt p_idx.2).2
    have hm1 : MemLp (fun w => (χtd w : ℂ) * BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) w) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs ((hpd.1.continuous.memLp_of_hasCompactSupport hpd.2 : MemLp _ 2 volume).restrict _)
    have hm2 : MemLp (fun w => (χtd w : ℂ) * (DTantd p_idx.1 w a p_idx.2 *
          BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) w)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (memLp_mul_bounded (hDT_cd p_idx.1 a p_idx.2) (hDT_cs p_idx.1 a p_idx.2) hm1).ae_eq (Filter.Eventually.of_forall fun w => by ring)
    have ht1 := memLp_mul_bounded (hDT_cd p_idx.1 a p_idx.2) (hDT_cs p_idx.1 a p_idx.2)
      (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm1).1)
    have ht2 := memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm2).1
    exact (hF a).2.integrable_mul ((ht1.sub ht2).star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [q3, T_tan]))
  have hi_q4 : ∀ b, IntegrableOn (fun y => F a y * starRingEnd ℂ (q4 b y))
      (C83.W9.HalfSpaceOpen n) volume := fun b => by
    have hm1 : MemLp (fun w => (χtd w : ℂ) * G_tot_sch b w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs (((hGt b).1.continuous.memLp_of_hasCompactSupport (hGt b).2 : MemLp _ 2 volume).restrict _)
    have hm2 : MemLp (fun w => (χtd w : ℂ) * (DZerotd w a b * G_tot_sch b w)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (memLp_mul_bounded (hDZ_cd a b) (hDZ_cs a b) hm1).ae_eq (Filter.Eventually.of_forall fun w => by ring)
    have ht1 := memLp_mul_bounded (hDZ_cd a b) (hDZ_cs a b)
      (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm1).1)
    have ht2 := memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm2).1
    exact (hF a).2.integrable_mul ((ht1.sub ht2).star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [q4, T_tan]))
  have hsplit_all :
      (∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
          ((∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
              DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
                T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) +
            (∑ b : FormIdx n p q, (S_mat a b * atd y) *
              (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
                T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) +
            (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
              (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
                T_tan r δ m χtd (fun w => DTantd i w a b *
                  BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) +
            (∑ b : FormIdx n p q,
              (DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
                T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y))) ∂volume) =
      (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q1 p_idx y) ∂volume) +
        (∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q2 b y) ∂volume) +
        (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q3 p_idx y) ∂volume) +
        (∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q4 b y) ∂volume) := by
    have hfun : (fun y => F a y * starRingEnd ℂ
        ((∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
              T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) +
          (∑ b : FormIdx n p q, (S_mat a b * atd y) *
            (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
              T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) +
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
              T_tan r δ m χtd (fun w => DTantd i w a b *
                BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) +
          (∑ b : FormIdx n p q,
            (DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
              T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y)))) =
        fun y =>
          (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (q1 p_idx y)) +
            (∑ b : FormIdx n p q, F a y * starRingEnd ℂ (q2 b y)) +
            (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (q3 p_idx y)) +
            (∑ b : FormIdx n p q, F a y * starRingEnd ℂ (q4 b y)) := funext fun y => by
      simp only [q1, q2, q3, q4, Fintype.sum_prod_type, map_add, map_sum, mul_add, Finset.mul_sum]
    rw [hfun]
    have hS1 : IntegrableOn (fun y => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (q1 p_idx y))
        (C83.W9.HalfSpaceOpen n) volume := integrable_finsetSum Finset.univ fun p_idx _ => hi_q1 p_idx
    have hS2 : IntegrableOn (fun y => ∑ b : FormIdx n p q, F a y * starRingEnd ℂ (q2 b y))
        (C83.W9.HalfSpaceOpen n) volume := integrable_finsetSum Finset.univ fun b _ => hi_q2 b
    have hS3 : IntegrableOn (fun y => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (q3 p_idx y))
        (C83.W9.HalfSpaceOpen n) volume := integrable_finsetSum Finset.univ fun p_idx _ => hi_q3 p_idx
    have hS4 : IntegrableOn (fun y => ∑ b : FormIdx n p q, F a y * starRingEnd ℂ (q4 b y))
        (C83.W9.HalfSpaceOpen n) volume := integrable_finsetSum Finset.univ fun b _ => hi_q4 b
    have hS12 : IntegrableOn (fun y => (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (q1 p_idx y)) +
        (∑ b : FormIdx n p q, F a y * starRingEnd ℂ (q2 b y))) (C83.W9.HalfSpaceOpen n) volume := hS1.add hS2
    have hS123 : IntegrableOn (fun y => ((∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (q1 p_idx y)) +
        (∑ b : FormIdx n p q, F a y * starRingEnd ℂ (q2 b y))) +
        (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (q3 p_idx y)))
        (C83.W9.HalfSpaceOpen n) volume := hS12.add hS3
    rw [integral_add hS123 hS4, integral_add hS12 hS3, integral_add hS1 hS2,
      integral_finsetSum Finset.univ fun p_idx _ => hi_q1 p_idx,
      integral_finsetSum Finset.univ fun b _ => hi_q2 b,
      integral_finsetSum Finset.univ fun p_idx _ => hi_q3 p_idx,
      integral_finsetSum Finset.univ fun b _ => hi_q4 b]
  have hq1_bnd :
      |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q1 p_idx y) ∂volume).re| ≤
        (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C1t p_idx) *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C2t p_idx) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q1 p_idx y) ∂volume).re|
        ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            (C1t (p_idx.1, a, p_idx.2) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              C2t (p_idx.1, a, p_idx.2) * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) := by
          refine Finset.sum_le_sum fun p_idx _ => ?_
          have hcongr : ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q1 p_idx y) ∂volume =
              ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (DTantd p_idx.1 y a p_idx.2 *
                (BoundaryCoords.chartTanDeriv p_idx.1 (T_tan r δ m χtd (G_tot_sch p_idx.2)) y -
                  T_tan r δ m χtd (BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2)) y)) ∂volume := by
            refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
            dsimp only [q1]
            unfold BoundaryCoords.chartTanDeriv
            rw [heq_p_T ⟨p_idx.1.1, by have := p_idx.1.isLt; omega⟩ p_idx.2 hy]
          rw [hcongr]
          exact hpt (p_idx.1, a, p_idx.2) hδ (hF a).1 (hF a).2 (hGt p_idx.2).1 (hGt p_idx.2).2
            (hGW p_idx.2).1 (hGW p_idx.2).2 (hp_gt_eq p_idx.2)
      _ ≤ (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C1t p_idx) *
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C2t p_idx) *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right ?_ (normSqH_nonneg _)
            rw [Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q => C1t p_idx),
              Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => C1t (p_idx.1, a, p_idx.2))]
            simp_rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => C1t (_, p_idx))]
            refine Finset.sum_le_sum fun i _ =>
              Finset.single_le_sum (f := fun a' => ∑ c, C1t (i, a', c))
                (fun _ _ => Finset.sum_nonneg fun _ _ => hC1t0 _) (Finset.mem_univ a)
          · calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
                  C2t (p_idx.1, a, p_idx.2) * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))
                ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
                    C2t (p_idx.1, a, p_idx.2) *
                      ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                  Finset.sum_le_sum fun p_idx _ => mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum
                      (f := fun c => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                      (fun _ _ => normSqH_nonneg _) (Finset.mem_univ p_idx.2)) (hC2t0 _)
              _ = (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, C2t (p_idx.1, a, p_idx.2)) *
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C2t p_idx) *
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                  rw [Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q => C2t p_idx),
                    Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => C2t (p_idx.1, a, p_idx.2))]
                  simp_rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => C2t (_, p_idx))]
                  refine Finset.sum_le_sum fun i _ =>
                    Finset.single_le_sum (f := fun a' => ∑ c, C2t (i, a', c))
                      (fun _ _ => Finset.sum_nonneg fun _ _ => hC2t0 _) (Finset.mem_univ a)
  have hq2_bnd :
      |(∑ b : FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q2 b y) ∂volume).re| ≤
        (∑ p_idx : Iout × FormIdx n p q, C1n p_idx) *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          (∑ p_idx : Iout × FormIdx n p q, C2n p_idx) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b : FormIdx n p q, |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q2 b y) ∂volume).re|
        ≤ ∑ b : FormIdx n p q,
            (C1n (a, b) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              C2n (a, b) * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hcongr : ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q2 b y) ∂volume =
              ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ ((S_mat a b * atd y) *
                (BoundaryCoords.chartNormDeriv S.hn (T_tan r δ m χtd (G_tot_sch b)) y -
                  T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) ∂volume := by
            refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
            dsimp only [q2]
            unfold BoundaryCoords.chartNormDeriv
            rw [heq_p_T (C87.chartNormalIdx S.hn) b hy]
          rw [hcongr]
          exact hpn (a, b) hδ (hF a).1 (hF a).2 (hGt b).1 (hGt b).2 (hGW b).1 (hGW b).2 (hp_gt_eq b)
      _ ≤ (∑ p_idx : Iout × FormIdx n p q, C1n p_idx) *
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            (∑ p_idx : Iout × FormIdx n p q, C2n p_idx) *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul]
          refine add_le_add ?_ ?_
          · refine mul_le_mul_of_nonneg_right ?_ (normSqH_nonneg _)
            rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => C1n p_idx)]
            exact Finset.single_le_sum (f := fun a' => ∑ b, C1n (a', b))
              (fun _ _ => Finset.sum_nonneg fun _ _ => hC1n0 _) (Finset.mem_univ a)
          · calc ∑ b : FormIdx n p q,
                  C2n (a, b) * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))
                ≤ ∑ b : FormIdx n p q,
                    C2n (a, b) * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                  Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                    (Finset.single_le_sum (f := fun c => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                      (fun _ _ => normSqH_nonneg _) (Finset.mem_univ b)) (hC2n0 _)
              _ = (∑ b : FormIdx n p q, C2n (a, b)) *
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                  (Finset.sum_mul _ _ _).symm
              _ ≤ (∑ p_idx : Iout × FormIdx n p q, C2n p_idx) *
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                  rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => C2n p_idx)]
                  exact Finset.single_le_sum (f := fun a' => ∑ b, C2n (a', b))
                    (fun _ _ => Finset.sum_nonneg fun _ _ => hC2n0 _) (Finset.mem_univ a)
  have hq3_bnd :
      |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q3 p_idx y) ∂volume).re| ≤
        ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) * Cχ_rp) *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ((4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cct p_idx) * Cχ_hi) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q3 p_idx y) ∂volume).re|
        ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            (Cχ_rp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              (4 : ℝ)⁻¹ * (Cct (p_idx.1, a, p_idx.2) * Cχ_hi) *
                normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) := by
          refine Finset.sum_le_sum fun p_idx _ => ?_
          let G_f : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * G_W p_idx.2 w
          have hGf_cd : ContDiff ℝ ∞ G_f := hχC_cd.mul (hGW p_idx.2).1
          have hGf_cs : HasCompactSupport G_f := hχC_cs.mul_right
          let G_tot : C87.ChartSpace n → ℂ := fun w =>
            (χtd w : ℂ) * BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) w
          have hpd := hcd_p ⟨p_idx.1.1, by have := p_idx.1.isLt; omega⟩ _ (hGt p_idx.2).1 (hGt p_idx.2).2
          have hGtot_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul hpd.1) hχC_cs.mul_right
          have hGtot_mem : MemLp G_tot 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs ((hpd.1.continuous.memLp_of_hasCompactSupport hpd.2 : MemLp _ 2 volume).restrict _)
          have hcongr : ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q3 p_idx y) ∂volume =
              ∫ y in C83.W9.HalfSpaceOpen n, Fχ y * starRingEnd ℂ
                (DTantd p_idx.1 y a p_idx.2 * TangentialBesselOp.tanBesselL2 r δ m G_tot y -
                  TangentialBesselOp.tanBesselL2 r δ m (fun w => DTantd p_idx.1 w a p_idx.2 * G_tot w) y) ∂volume := by
            have h_mul3 : (fun w => (χtd w : ℂ) * (DTantd p_idx.1 w a p_idx.2 *
                  BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) w)) =
                fun w => DTantd p_idx.1 w a p_idx.2 * G_tot w :=
              funext fun w => by dsimp only [G_tot]; ring
            refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
            dsimp only [q3, Fχ, T_tan]
            rw [h_mul3]
            change F a y * starRingEnd ℂ (DTantd p_idx.1 y a p_idx.2 * ((χtd y : ℂ) *
                TangentialBesselOp.tanBesselL2 r δ m G_tot y) -
                (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (fun w => DTantd p_idx.1 w a p_idx.2 * G_tot w) y) = _
            simp only [Complex.conj_ofReal, map_sub, map_mul]
            ring
          rw [hcongr]
          have hb := hct (p_idx.1, a, p_idx.2) hδ (τ := 1) zero_lt_one hFχ_sl hFχ_mem hGtot_sl hGtot_mem
            hGf_cd hGf_cs fun y hy => by
              have hev : G_tot_sch p_idx.2 =ᶠ[𝓝 y] fun z => (κtd_fn z : ℂ) * G_Φ p_idx.2 z :=
                Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, hGt_eq p_idx.2⟩
              have hder_gt : BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) y =
                  dκ_tan p_idx.1 y * G_Φ p_idx.2 y + (κtd_fn y : ℂ) * BoundaryCoords.chartTanDeriv p_idx.1 (G_Φ p_idx.2) y := by
                have h1 : BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) y =
                    BoundaryCoords.chartTanDeriv p_idx.1 (fun z => (κtd_fn z : ℂ) * G_Φ p_idx.2 z) y := by
                  change (fderiv ℝ (G_tot_sch p_idx.2) y) _ = _
                  rw [hev.fderiv_eq]; rfl
                rw [h1]
                exact chartTanDeriv_mul_leibniz p_idx.1 ((hκC_cd.differentiable (by simp)) y)
                  (((hGΦ p_idx.2).1.differentiable (by simp)) y)
              have hder_Φ := chartTanDeriv_T_tan_eq_two_terms r δ m hδ hm hχtd_cd hGf_cd hGf_cs
                (fun _ => rfl) (hΦ_eq p_idx.2) p_idx.1 hy
              have hΦ_y : G_Φ p_idx.2 y = (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m G_f y := by
                rw [hΦ_eq p_idx.2 y hy]
                simp only [T_tan]
                rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm
                  (sliceCCInf_of_contDiff_hasCompactSupport hGf_cd hGf_cs) (fun _ _ => rfl) hy]
              change (χtd y : ℂ) * BoundaryCoords.chartTanDeriv p_idx.1 (G_tot_sch p_idx.2) y = _
              rw [hder_gt, hder_Φ, hΦ_y]
              ring
          have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport (hGW p_idx.2).1 (hGW p_idx.2).2
          have hGW_mem : MemLp (G_W p_idx.2) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hGW p_idx.2).1.continuous.memLp_of_hasCompactSupport (hGW p_idx.2).2 : MemLp _ 2 volume).restrict _
          have hχ_b : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m G_f) ≤
              Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2)) :=
            (hCχ_hi hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ_hi0)
          have h41 : (4 * (1 : ℝ))⁻¹ = (4 : ℝ)⁻¹ := by norm_num
          rw [one_mul, h41] at hb
          calc |(∫ y in C83.W9.HalfSpaceOpen n, Fχ y * starRingEnd ℂ _ ∂volume).re|
              ≤ normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m Fχ) +
                  (4 : ℝ)⁻¹ * Cct (p_idx.1, a, p_idx.2) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m G_f) := hb
            _ ≤ Cχ_rp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
                  (4 : ℝ)⁻¹ * (Cct (p_idx.1, a, p_idx.2) * Cχ_hi) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2)) := by
                refine add_le_add hFχ_b ?_
                calc (4 : ℝ)⁻¹ * Cct (p_idx.1, a, p_idx.2) *
                      normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m G_f)
                    ≤ (4 : ℝ)⁻¹ * Cct (p_idx.1, a, p_idx.2) *
                        (Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) :=
                      mul_le_mul_of_nonneg_left hχ_b (mul_nonneg (by norm_num) (hCct0 _))
                  _ = _ := by ring
      _ ≤ ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) * Cχ_rp) *
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            ((4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cct p_idx) * Cχ_hi) *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
          have hcard3_mul : (Fintype.card (Fin (2 * n - 1) × FormIdx n p q) : ℝ) *
                (Cχ_rp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a))) =
              ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) * Cχ_rp) *
                normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) := by
            rw [Fintype.card_prod, Nat.cast_mul]; ring
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard3_mul]
          refine add_le_add le_rfl ?_
          calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
                  (4 : ℝ)⁻¹ * (Cct (p_idx.1, a, p_idx.2) * Cχ_hi) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))
              ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
                  (4 : ℝ)⁻¹ * (Cct (p_idx.1, a, p_idx.2) * Cχ_hi) *
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                Finset.sum_le_sum fun p_idx _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum
                    (f := fun c : FormIdx n p q => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                    (fun _ _ => normSqH_nonneg _) (Finset.mem_univ p_idx.2))
                  (mul_nonneg (by norm_num) (mul_nonneg (hCct0 _) hCχ_hi0))
            _ = (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (4 : ℝ)⁻¹ * (Cct (p_idx.1, a, p_idx.2) * Cχ_hi)) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ((4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cct p_idx) * Cχ_hi) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hCχ_hi0
                rw [Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q => Cct p_idx),
                  Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => Cct (p_idx.1, a, p_idx.2))]
                simp_rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => Cct (_, p_idx))]
                refine Finset.sum_le_sum fun i _ =>
                  Finset.single_le_sum (f := fun a' => ∑ c, Cct (i, a', c))
                    (fun _ _ => Finset.sum_nonneg fun _ _ => hCct0 _) (Finset.mem_univ a)
  have hq4_bnd :
      |(∑ b : FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q4 b y) ∂volume).re| ≤
        ((Fintype.card (FormIdx n p q) : ℝ) * Cχ_rp) *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ((4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Ccz p_idx) * Cχ_lo) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b : FormIdx n p q, |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q4 b y) ∂volume).re|
        ≤ ∑ b : FormIdx n p q,
            (Cχ_rp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              (4 : ℝ)⁻¹ * (Ccz (a, b) * Cχ_lo) *
                normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) := by
          refine Finset.sum_le_sum fun b _ => ?_
          let G_f : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * G_W b w
          have hGf_cd : ContDiff ℝ ∞ G_f := hχC_cd.mul (hGW b).1
          have hGf_cs : HasCompactSupport G_f := hχC_cs.mul_right
          have hGf_sl := sliceCCInf_of_contDiff_hasCompactSupport hGf_cd hGf_cs
          have hGf_mem : MemLp G_f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            (hGf_cd.continuous.memLp_of_hasCompactSupport hGf_cs : MemLp _ 2 volume).restrict _
          let G_tot : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * G_tot_sch b w
          have hGtot_sl : SliceCCInfOnHalfSpace G_tot :=
            sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGt b).1) hχC_cs.mul_right
          have hGtot_mem : MemLp G_tot 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs
              (((hGt b).1.continuous.memLp_of_hasCompactSupport (hGt b).2 : MemLp _ 2 volume).restrict _)
          have hcongr : ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q4 b y) ∂volume =
              ∫ y in C83.W9.HalfSpaceOpen n, Fχ y * starRingEnd ℂ
                (DZerotd y a b * TangentialBesselOp.tanBesselL2 r δ m G_tot y -
                  TangentialBesselOp.tanBesselL2 r δ m (fun w => DZerotd w a b * G_tot w) y) ∂volume := by
            have h_mul4 : (fun w => (χtd w : ℂ) * (DZerotd w a b * G_tot_sch b w)) =
                fun w => DZerotd w a b * G_tot w :=
              funext fun w => by dsimp only [G_tot]; ring
            refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
            dsimp only [q4, Fχ, T_tan]
            rw [h_mul4]
            change F a y * starRingEnd ℂ (DZerotd y a b * ((χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m G_tot y) -
                (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (fun w => DZerotd w a b * G_tot w) y) = _
            simp only [Complex.conj_ofReal, map_sub, map_mul]
            ring
          rw [hcongr]
          have hb := hcz (a, b) hδ (τ := 1) zero_lt_one hFχ_sl hFχ_mem hGtot_sl hGtot_mem hGf_sl hGf_mem fun y hy => by
            dsimp only [G_tot]
            rw [hp_gt_eq b y hy]
            ring
          have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport (hGW b).1 (hGW b).2
          have hGW_mem : MemLp (G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hGW b).1.continuous.memLp_of_hasCompactSupport (hGW b).2 : MemLp _ 2 volume).restrict _
          have hχ_b : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f) ≤
              Cχ_lo * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) :=
            (hCχ_lo hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ_lo0)
          have h41 : (4 * (1 : ℝ))⁻¹ = (4 : ℝ)⁻¹ := by norm_num
          rw [one_mul, h41] at hb
          calc |(∫ y in C83.W9.HalfSpaceOpen n, Fχ y * starRingEnd ℂ _ ∂volume).re|
              ≤ normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m Fχ) +
                  (4 : ℝ)⁻¹ * Ccz (a, b) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f) := hb
            _ ≤ Cχ_rp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
                  (4 : ℝ)⁻¹ * (Ccz (a, b) * Cχ_lo) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) := by
                refine add_le_add hFχ_b ?_
                calc (4 : ℝ)⁻¹ * Ccz (a, b) *
                      normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f)
                    ≤ (4 : ℝ)⁻¹ * Ccz (a, b) *
                        (Cχ_lo * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) :=
                      mul_le_mul_of_nonneg_left hχ_b (mul_nonneg (by norm_num) (hCcz0 _))
                  _ = _ := by ring
      _ ≤ ((Fintype.card (FormIdx n p q) : ℝ) * Cχ_rp) *
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            ((4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Ccz p_idx) * Cχ_lo) *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
          have hcard4_mul : (Fintype.card (FormIdx n p q) : ℝ) *
                (Cχ_rp * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a))) =
              ((Fintype.card (FormIdx n p q) : ℝ) * Cχ_rp) *
                normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) := by ring
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard4_mul]
          refine add_le_add le_rfl ?_
          calc ∑ b : FormIdx n p q,
                  (4 : ℝ)⁻¹ * (Ccz (a, b) * Cχ_lo) *
                    normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))
              ≤ ∑ b : FormIdx n p q,
                  (4 : ℝ)⁻¹ * (Ccz (a, b) * Cχ_lo) *
                    ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum
                    (f := fun c : FormIdx n p q => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                    (fun _ _ => normSqH_nonneg _) (Finset.mem_univ b))
                  (mul_nonneg (by norm_num) (mul_nonneg (hCcz0 _) hCχ_lo0))
            _ = (∑ b : FormIdx n p q, (4 : ℝ)⁻¹ * (Ccz (a, b) * Cχ_lo)) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ((4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Ccz p_idx) * Cχ_lo) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hCχ_lo0
                rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => Ccz p_idx)]
                exact Finset.single_le_sum (f := fun a' => ∑ c : FormIdx n p q, Ccz (a', c))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => hCcz0 _) (Finset.mem_univ a)
  rw [hsplit_all, Complex.add_re, Complex.add_re, Complex.add_re]
  have htri : |(((∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q1 p_idx y) ∂volume).re +
        (∑ b : FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q2 b y) ∂volume).re) +
        (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q3 p_idx y) ∂volume).re) +
        (∑ b : FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q4 b y) ∂volume).re| ≤
      |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q1 p_idx y) ∂volume).re| +
        |(∑ b : FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q2 b y) ∂volume).re| +
        |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q3 p_idx y) ∂volume).re| +
        |(∑ b : FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (q4 b y) ∂volume).re| :=
    (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)
  have hF_nn : 0 ≤ normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) := normSqH_nonneg _
  have hG_nn : 0 ≤ ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
    Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have h4 := add_le_add (add_le_add (add_le_add hq1_bnd hq2_bnd) hq3_bnd) hq4_bnd
  have hre :
      ((∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C1t p_idx) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, C2t p_idx) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) +
        ((∑ p_idx : Iout × FormIdx n p q, C1n p_idx) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          (∑ p_idx : Iout × FormIdx n p q, C2n p_idx) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) +
        ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) * Cχ_rp *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          (4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cct p_idx) * Cχ_hi *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) +
        ((Fintype.card (FormIdx n p q) : ℝ) * Cχ_rp *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          (4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Ccz p_idx) * Cχ_lo *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) =
      C_F * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
        C_G * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    dsimp only [C_F, C_G]
    ring
  have hmax : C_F * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
        C_G * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) ≤
      max C_F C_G * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
        ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left C_F C_G) hF_nn)
      (mul_le_mul_of_nonneg_right (le_max_right C_F C_G) hG_nn)
  exact htri.trans (h4.trans ((le_of_eq hre).trans hmax))

private lemma evalFirstOrderOp_comm_T_tan_adjoint_diff_eq {n p q : ℕ} (S : C83.W9.Setting n)
    (r δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hm : r ≤ (2 * m : ℝ))
    (χtd κtd_fn κtd_inv : C87.ChartSpace n → ℝ)
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (hκi_cd : ContDiff ℝ ∞ κtd_inv) (_hκi_cs : HasCompactSupport κtd_inv)
    (hκ_inv_eq : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1)
    (atd : C87.ChartSpace n → ℂ)
    (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    {Iout : Type} [Fintype Iout]
    (S_mat : Matrix Iout (FormIdx n p q) ℂ)
    (DTantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (DZerotd : C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (hDT_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => DTantd i y a b))
    (hDT_cs : ∀ i a b, HasCompactSupport (fun y => DTantd i y a b))
    (hDZ_cd : ∀ a b, ContDiff ℝ ∞ (fun y => DZerotd y a b))
    (hDZ_cs : ∀ a b, HasCompactSupport (fun y => DZerotd y a b))
    (G_Φ G_tot_sch T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hGΦ : ∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b))
    (hGt : ∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b))
    (hT : ∀ b, ContDiff ℝ ∞ (T_Gtot b) ∧ HasCompactSupport (T_Gtot b))
    (hGt_eq : ∀ b y, y.2 < 0 → G_tot_sch b y = (κtd_fn y : ℂ) * G_Φ b y)
    (hT_eq : ∀ b y, y.2 < 0 → T_Gtot b y = T_tan r δ m χtd (G_tot_sch b) y)
    (hT_out : ∀ b y, y ∉ tsupport χtd → T_Gtot b y = 0)
    (a : Iout) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    (κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd
        (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y -
      T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
        evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y =
    ((∑ b : FormIdx n p q,
        (((κtd_fn y : ℂ) * atd y * S_mat a b *
            BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_inv z : ℂ)) y) * (χtd y : ℂ)) *
          TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch b w) y) +
      (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
        (((κtd_fn y : ℂ) * DTantd p_idx.1 y a p_idx.2 *
            BoundaryCoords.chartTanDeriv p_idx.1 (fun z => (κtd_inv z : ℂ)) y) * (χtd y : ℂ)) *
          TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch p_idx.2 w) y)) +
      ((∑ b : FormIdx n p q, (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
          (fun w => (χtd w : ℂ) * (atd w * S_mat a b *
            BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ)) w) * G_Φ b w) y) +
        (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
          (fun w => (χtd w : ℂ) * (DTantd p_idx.1 w a p_idx.2 *
            BoundaryCoords.chartTanDeriv p_idx.1 (fun z => (κtd_fn z : ℂ)) w) * G_Φ p_idx.2 w) y)) +
      (((∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
            T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) +
        (∑ b : FormIdx n p q, (S_mat a b * atd y) *
          (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
            T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) +
        (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
            T_tan r δ m χtd (fun w => DTantd i w a b *
              BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) +
        (∑ b : FormIdx n p q,
          (DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
            T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y))) +
        (∑ b : FormIdx n p q,
          (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
            T_tan r δ m χtd (fun w => S_mat a b * atd w *
              BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y))) := by
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  have hκiC_cd : ContDiff ℝ ∞ (fun z => (κtd_inv z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκi_cd
  let dκ : C87.ChartSpace n → ℂ := BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ))
  let dκ_tan : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i =>
    BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ))
  let dκi : C87.ChartSpace n → ℂ := BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_inv z : ℂ))
  let dκi_tan : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i =>
    BoundaryCoords.chartTanDeriv i (fun z => (κtd_inv z : ℂ))
  have hdκ_cd : ContDiff ℝ ∞ dκ := (hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdκt_cd : ∀ i, ContDiff ℝ ∞ (dκ_tan i) := fun i => (hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  let ψ_p1_n : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
    (κtd_fn w : ℂ) * atd w * S_mat a b * dκi w
  let ψ_p1_t : Fin (2 * n - 1) → FormIdx n p q → C87.ChartSpace n → ℂ := fun i b w =>
    (κtd_fn w : ℂ) * DTantd i w a b * dκi_tan i w
  let rem_p1_n : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
    (ψ_p1_n b w * (χtd w : ℂ)) * TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_tot_sch b z) w
  let rem_p1_t : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx w =>
    (ψ_p1_t p_idx.1 p_idx.2 w * (χtd w : ℂ)) *
      TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_tot_sch p_idx.2 z) w
  let sl_n_sch : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
    (χtd w : ℂ) * (atd w * S_mat a b * dκ w) * G_Φ b w
  let sl_t_sch : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx w =>
    (χtd w : ℂ) * (DTantd p_idx.1 w a p_idx.2 * dκ_tan p_idx.1 w) * G_Φ p_idx.2 w
  have hsl_n_prop : ∀ b, ContDiff ℝ ∞ (sl_n_sch b) ∧ HasCompactSupport (sl_n_sch b) := fun b =>
    ⟨(hχC_cd.mul ((hatd_cd.mul contDiff_const).mul hdκ_cd)).mul (hGΦ b).1,
      (hχC_cs.mul_right).mul_right⟩
  have hsl_t_prop : ∀ p_idx, ContDiff ℝ ∞ (sl_t_sch p_idx) ∧ HasCompactSupport (sl_t_sch p_idx) := fun p_idx =>
    ⟨(hχC_cd.mul ((hDT_cd _ _ _).mul (hdκt_cd _))).mul (hGΦ p_idx.2).1,
      (hχC_cs.mul_right).mul_right⟩
  let rem_p2_n : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
    (χtd w : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (sl_n_sch b) w
  let rem_p2_t : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx w =>
    (χtd w : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (sl_t_sch p_idx) w
  let rem_tz : C87.ChartSpace n → ℂ := fun w =>
    (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
        DTantd i w a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) w -
          T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) w)) +
      (∑ b : FormIdx n p q, (S_mat a b * atd w) *
        (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) w -
          T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) w)) +
      (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
        (DTantd i w a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) w -
          T_tan r δ m χtd (fun z => DTantd i z a b *
            BoundaryCoords.chartTanDeriv i (G_tot_sch b) z) w)) +
      (∑ b : FormIdx n p q,
        (DZerotd w a b * T_tan r δ m χtd (G_tot_sch b) w -
          T_tan r δ m χtd (fun z => DZerotd z a b * G_tot_sch b z) w))
  let rem_norm : C87.ChartSpace n → ℂ := fun w =>
    ∑ b : FormIdx n p q,
      (S_mat a b * atd w * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) w -
        T_tan r δ m χtd (fun z => S_mat a b * atd z *
          BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) z) w)
  change (κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd
        (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y -
      T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
        evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y =
    ((∑ b : FormIdx n p q, rem_p1_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p1_t p_idx y)) +
      ((∑ b : FormIdx n p q, rem_p2_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p2_t p_idx y)) +
      (rem_tz y + rem_norm y)
  have hsm1 := evalFirstOrderOp_smul_real S.hn atd S_mat DTantd DZerotd hκi_cd
    (fun b => ((hT b).1.differentiable (by simp)) y) a
  have hkill : (κtd_fn y : ℂ) * ((κtd_inv y : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd T_Gtot a y) =
      evalFirstOrderOp S.hn atd S_mat DTantd DZerotd T_Gtot a y := by
    by_cases hy_ts : y ∈ tsupport χtd
    · have h1 := hκ_inv_eq y hy_ts
      have h1C : (κtd_fn y : ℂ) * (κtd_inv y : ℂ) = 1 := by exact_mod_cast h1
      rw [← mul_assoc, h1C, one_mul]
    · have hev0 : ∀ b, T_Gtot b =ᶠ[𝓝 y] fun _ => (0 : ℂ) := fun b =>
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport χtd)ᶜ, (isClosed_tsupport χtd).isOpen_compl.mem_nhds hy_ts, hT_out b⟩
      have hderiv0 : ∀ μ b, C87.partialChart μ (T_Gtot b) y = 0 := fun μ b => by
        simp [C87.partialChart, (hev0 b).fderiv_eq]
      have heval0 : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd T_Gtot a y = 0 := by
        unfold evalFirstOrderOp BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv
        simp only [hderiv0, Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
        simp [hT_out _ y hy_ts]
      rw [heval0, mul_zero, mul_zero]
  have hp1_eq : (κtd_fn y : ℂ) * (atd y * S_mat.mulVec (fun b =>
        BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_inv z : ℂ)) y * T_Gtot b y) a +
        ∑ i : Fin (2 * n - 1), (DTantd i y).mulVec (fun b =>
          BoundaryCoords.chartTanDeriv i (fun z => (κtd_inv z : ℂ)) y * T_Gtot b y) a) =
      (∑ b : FormIdx n p q, rem_p1_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p1_t p_idx y) := by
    have hT_y : ∀ b, T_Gtot b y = (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m
        (fun w => (χtd w : ℂ) * G_tot_sch b w) y := fun b => by
      rw [hT_eq b y hy]; rfl
    have hp1n : (κtd_fn y : ℂ) * (atd y * S_mat.mulVec (fun b =>
          BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_inv z : ℂ)) y * T_Gtot b y) a) =
        ∑ b : FormIdx n p q, rem_p1_n b y := by
      simp only [Matrix.mulVec, dotProduct, rem_p1_n, ψ_p1_n, dκi, hT_y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_; ring
    have hp1t : (κtd_fn y : ℂ) * (∑ i : Fin (2 * n - 1), (DTantd i y).mulVec (fun b =>
          BoundaryCoords.chartTanDeriv i (fun z => (κtd_inv z : ℂ)) y * T_Gtot b y) a) =
        ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p1_t p_idx y := by
      rw [Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => rem_p1_t p_idx y)]
      simp only [Matrix.mulVec, dotProduct, rem_p1_t, ψ_p1_t, dκi_tan, hT_y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
    rw [mul_add, hp1n, hp1t]
  have hsm2 : ∀ w : C87.ChartSpace n, w.2 < 0 →
      evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a w -
        (κtd_fn w : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w =
      (∑ b : FormIdx n p q, atd w * S_mat a b * dκ w * G_Φ b w) +
        (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i w a b * dκ_tan i w * G_Φ b w) := fun w hw => by
    have h1 : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a w =
        evalFirstOrderOp S.hn atd S_mat DTantd DZerotd (fun c z => (κtd_fn z : ℂ) * G_Φ c z) a w :=
      evalFirstOrderOp_eqOn_halfSpace S.hn atd S_mat DTantd DZerotd hGt_eq a hw
    have h2 := evalFirstOrderOp_smul_real S.hn atd S_mat DTantd DZerotd hκ_cd
      (fun b => ((hGΦ b).1.differentiable (by simp)) w) a
    rw [h1, h2]
    simp only [Matrix.mulVec, dotProduct, dκ, dκ_tan, Finset.mul_sum]
    rw [add_assoc, add_sub_cancel_left]
    congr 1
    · refine Finset.sum_congr rfl fun _ _ => ?_; ring
    · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
  have heval_prop : ∀ (G : FormIdx n p q → C87.ChartSpace n → ℂ),
      (∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b)) →
      (ContDiff ℝ ∞ (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G a) ∧
        HasCompactSupport (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G a)) := fun G hG => by
    have h_eq : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G a = fun w =>
        atd w * (∑ b : FormIdx n p q, S_mat a b * BoundaryCoords.chartNormDeriv S.hn (G b) w) +
        (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i w a b * BoundaryCoords.chartTanDeriv i (G b) w) +
        (∑ b : FormIdx n p q, DZerotd w a b * G b w) := funext fun w => by
      simp [evalFirstOrderOp, Matrix.mulVec, dotProduct]
    rw [h_eq]
    constructor
    · unfold BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv C87.partialChart
      exact ((hatd_cd.mul (ContDiff.sum fun b _ => contDiff_const.mul
          (((hG b).1.fderiv_right (by simp)).clm_apply contDiff_const))).add
        (ContDiff.sum fun i _ => ContDiff.sum fun b _ => (hDT_cd i a b).mul
          (((hG b).1.fderiv_right (by simp)).clm_apply contDiff_const))).add
        (ContDiff.sum fun b _ => (hDZ_cd a b).mul (hG b).1)
    · have h_tan : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n - 1))), HasCompactSupport (fun w =>
          ∑ b : FormIdx n p q, DTantd i w a b * BoundaryCoords.chartTanDeriv i (G b) w) := fun i _ =>
        hasCompactSupport_sum (f := fun b w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G b) w)
          fun b _ => (hDT_cs i a b).mul_right
      have h_zero : HasCompactSupport (fun w => ∑ b : FormIdx n p q, DZerotd w a b * G b w) :=
        hasCompactSupport_sum (f := fun b w => DZerotd w a b * G b w) fun b _ => (hDZ_cs a b).mul_right
      exact (hatd_cs.mul_right.add (hasCompactSupport_sum h_tan)).add h_zero
  have hp2_eq : T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a) y -
      T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y =
      (∑ b : FormIdx n p q, rem_p2_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p2_t p_idx y) := by
    have hGΦ_ev := heval_prop G_Φ hGΦ
    have hGt_ev := heval_prop G_tot_sch hGt
    have hu2_sl : SliceCCInfOnHalfSpace (fun w => (χtd w : ℂ) *
        ((κtd_fn w : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w)) :=
      sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hκC_cd.mul hGΦ_ev.1)) hχC_cs.mul_right
    have hsn_sl : ∀ b ∈ (Finset.univ : Finset (FormIdx n p q)), SliceCCInfOnHalfSpace (sl_n_sch b) :=
      fun b _ => sliceCCInf_of_contDiff_hasCompactSupport (hsl_n_prop b).1 (hsl_n_prop b).2
    have hst_sl : ∀ p_idx ∈ (Finset.univ : Finset (Fin (2 * n - 1) × FormIdx n p q)),
        SliceCCInfOnHalfSpace (sl_t_sch p_idx) :=
      fun p_idx _ => sliceCCInf_of_contDiff_hasCompactSupport (hsl_t_prop p_idx).1 (hsl_t_prop p_idx).2
    have hsum_sl : SliceCCInfOnHalfSpace
        (fun w => (∑ b : FormIdx n p q, sl_n_sch b w) +
          (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, sl_t_sch p_idx w)) :=
      sliceCCInf_add (sliceCCInf_sum _ _ hsn_sl) (sliceCCInf_sum _ _ hst_sl)
    have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
        (χtd w : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a w =
          (χtd w : ℂ) * ((κtd_fn w : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) +
            ((∑ b : FormIdx n p q, sl_n_sch b w) +
              (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, sl_t_sch p_idx w)) := fun w hw => by
      have h2 := hsm2 w hw
      have hadd : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a w =
          (κtd_fn w : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w +
            ((∑ b : FormIdx n p q, atd w * S_mat a b * dκ w * G_Φ b w) +
              (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i w a b * dκ_tan i w * G_Φ b w)) :=
        eq_add_of_sub_eq' h2
      rw [hadd, Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => sl_t_sch p_idx w)]
      rw [mul_add, mul_add]
      simp only [sl_n_sch, sl_t_sch, Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ ?_)
      · refine Finset.sum_congr rfl fun _ _ => ?_; ring
      · refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
    have hL_eq : T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a) y =
        T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y +
          ((∑ b : FormIdx n p q, rem_p2_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p2_t p_idx y)) := by
      dsimp only [T_tan, rem_p2_n, rem_p2_t]
      rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm (sliceCCInf_add hu2_sl hsum_sl) heq_w hy,
        tanBesselL2_add_halfSpace r δ m hδ hm hu2_sl hsum_sl hy,
        tanBesselL2_add_halfSpace r δ m hδ hm (sliceCCInf_sum _ _ hsn_sl) (sliceCCInf_sum _ _ hst_sl) hy,
        tanBesselL2_sum_halfSpace r δ m hδ hm Finset.univ sl_n_sch hsn_sl hy,
        tanBesselL2_sum_halfSpace r δ m hδ hm Finset.univ sl_t_sch hst_sl hy]
      simp only [mul_add, Finset.mul_sum]
    exact sub_eq_of_eq_add' hL_eq
  have hsplit_T_Gtot : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd T_Gtot a y -
      T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a) y =
      rem_tz y + rem_norm y := by
    have h_lin : T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a) y =
        (∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => S_mat a b * atd w *
          BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y) +
        (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => DTantd i w a b *
          BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y) +
        (∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y) := by
      have hnd_cd : ∀ b, ContDiff ℝ ∞ (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) := fun b =>
        ((hGt b).1.fderiv_right (by simp)).clm_apply contDiff_const
      have hnd_cs : ∀ b, HasCompactSupport (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) := fun b =>
        HasCompactSupport.of_support_subset_isCompact (hGt b).2.isCompact fun w hw => by
          by_contra hnot
          have hev0 : G_tot_sch b =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (G_tot_sch b))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
          exact hw (by simp [BoundaryCoords.chartNormDeriv, C87.partialChart, hev0.fderiv_eq])
      have htd_cd : ∀ i b, ContDiff ℝ ∞ (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) := fun i b =>
        ((hGt b).1.fderiv_right (by simp)).clm_apply contDiff_const
      have htd_cs : ∀ i b, HasCompactSupport (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) := fun i b =>
        HasCompactSupport.of_support_subset_isCompact (hGt b).2.isCompact fun w hw => by
          by_contra hnot
          have hev0 : G_tot_sch b =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (G_tot_sch b))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
          exact hw (by simp [BoundaryCoords.chartTanDeriv, C87.partialChart, hev0.fderiv_eq])
      have ht1 : ∀ b, SliceCCInfOnHalfSpace (fun w => S_mat a b * atd w *
          BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) := fun b =>
        sliceCCInf_of_contDiff_hasCompactSupport
          ((contDiff_const.mul hatd_cd).mul (hnd_cd b)) (hatd_cs.mul_left.mul_right)
      have ht2 : ∀ i b, SliceCCInfOnHalfSpace (fun w => DTantd i w a b *
          BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) := fun i b =>
        sliceCCInf_of_contDiff_hasCompactSupport
          ((hDT_cd i a b).mul (htd_cd i b)) ((hDT_cs i a b).mul_right)
      have ht3 : ∀ b, SliceCCInfOnHalfSpace (fun w => DZerotd w a b * G_tot_sch b w) := fun b =>
        sliceCCInf_of_contDiff_hasCompactSupport
          ((hDZ_cd a b).mul (hGt b).1) ((hDZ_cs a b).mul_right)
      have hf_eq : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a =
          fun w =>
            (∑ b : FormIdx n p q, S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) +
            (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i w a b *
              BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) +
            (∑ b : FormIdx n p q, DZerotd w a b * G_tot_sch b w) := funext fun w => by
        unfold evalFirstOrderOp
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun b _ => by ring
      have hS2_sl : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n - 1))),
          SliceCCInfOnHalfSpace (fun w => ∑ b : FormIdx n p q,
            DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) := fun i _ =>
        sliceCCInf_sum _ _ fun b _ => ht2 i b
      have hB_lin :
          T_tan r δ m χtd (fun w => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
              DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y =
            ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
              T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y :=
        (T_tan_sum_halfSpace r δ m hδ hm χtd hχtd_cd Finset.univ _ hS2_sl hy).trans
          (Finset.sum_congr rfl fun i _ =>
            T_tan_sum_halfSpace r δ m hδ hm χtd hχtd_cd Finset.univ _ (fun b _ => ht2 i b) hy)
      rw [hf_eq, T_tan_add_halfSpace r δ m hδ hm χtd hχtd_cd
          (sliceCCInf_add (sliceCCInf_sum _ _ fun b _ => ht1 b) (sliceCCInf_sum _ _ hS2_sl))
          (sliceCCInf_sum _ _ fun b _ => ht3 b) hy,
        T_tan_add_halfSpace r δ m hδ hm χtd hχtd_cd
          (sliceCCInf_sum _ _ fun b _ => ht1 b) (sliceCCInf_sum _ _ hS2_sl) hy,
        T_tan_sum_halfSpace r δ m hδ hm χtd hχtd_cd Finset.univ _ (fun b _ => ht1 b) hy,
        hB_lin,
        T_tan_sum_halfSpace r δ m hδ hm χtd hχtd_cd Finset.univ _ (fun b _ => ht3 b) hy]
    have h0 : evalFirstOrderOp S.hn atd S_mat DTantd DZerotd T_Gtot a y =
        (∑ b : FormIdx n p q, S_mat a b * atd y * BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y) +
        (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i y a b *
          BoundaryCoords.chartTanDeriv i (T_Gtot b) y) +
        (∑ b : FormIdx n p q, DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y) := by
      unfold evalFirstOrderOp
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      have ha : (∑ x, atd y * (S_mat a x * BoundaryCoords.chartNormDeriv S.hn (T_Gtot x) y)) =
          ∑ b : FormIdx n p q, S_mat a b * atd y * BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y :=
        Finset.sum_congr rfl fun b _ => by ring
      have hc : (∑ x, DZerotd y a x * T_Gtot x y) =
          ∑ b : FormIdx n p q, DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y :=
        Finset.sum_congr rfl fun b _ => by rw [hT_eq b y hy]
      rw [ha, hc]
    rw [h0, h_lin]
    dsimp only [rem_tz, rem_norm]
    have hn1 : (∑ b : FormIdx n p q, S_mat a b * atd y *
          (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
            T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) =
        (∑ b : FormIdx n p q, S_mat a b * atd y * BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y) -
          (∑ b : FormIdx n p q, S_mat a b * atd y *
            T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have ht1_eq : (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
            T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) =
        (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q, DTantd i y a b * BoundaryCoords.chartTanDeriv i (T_Gtot b) y) -
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have ht2_eq : (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
            T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) =
        (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y) -
          (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
            T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y) := by
      simp_rw [Finset.sum_sub_distrib]
    have hz_eq : (∑ b : FormIdx n p q,
          (DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
            T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y)) =
        (∑ b : FormIdx n p q, DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y) -
          (∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y) := by
      simp_rw [Finset.sum_sub_distrib]
    have hn2 : (∑ b : FormIdx n p q,
          (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
            T_tan r δ m χtd (fun w => S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y)) =
        (∑ b : FormIdx n p q, S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y) -
          (∑ b : FormIdx n p q, T_tan r δ m χtd (fun w => S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y) := by
      simp_rw [Finset.sum_sub_distrib]
    rw [hn1, ht1_eq, ht2_eq, hz_eq, hn2]
    ring
  calc (κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd
          (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y -
        T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
          evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y
      = (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd T_Gtot a y -
          T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a) y) +
        (T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_tot_sch a) y -
          T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
            evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y) +
        (κtd_fn y : ℂ) * (atd y * S_mat.mulVec (fun b =>
          BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_inv z : ℂ)) y * T_Gtot b y) a +
          ∑ i : Fin (2 * n - 1), (DTantd i y).mulVec (fun b =>
            BoundaryCoords.chartTanDeriv i (fun z => (κtd_inv z : ℂ)) y * T_Gtot b y) a) := by
        rw [hsm1, mul_add, mul_add, hkill]; ring
    _ = ((∑ b : FormIdx n p q, rem_p1_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p1_t p_idx y)) +
          ((∑ b : FormIdx n p q, rem_p2_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p2_t p_idx y)) +
          (rem_tz y + rem_norm y) := by
        rw [hsplit_T_Gtot, hp2_eq, hp1_eq]; ring

private lemma evalFirstOrderOp_comm_T_tan_adjoint_hi_tz {n p q : ℕ} (S : C83.W9.Setting n)
    (r δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hm : r ≤ (2 * m : ℝ))
    (χtd : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (atd : C87.ChartSpace n → ℂ) (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    {Iout : Type}
    (S_mat : Matrix Iout (FormIdx n p q) ℂ)
    (DTantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (DZerotd : C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (hDT_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => DTantd i y a b))
    (hDT_cs : ∀ i a b, HasCompactSupport (fun y => DTantd i y a b))
    (hDZ_cd : ∀ a b, ContDiff ℝ ∞ (fun y => DZerotd y a b))
    (hDZ_cs : ∀ a b, HasCompactSupport (fun y => DZerotd y a b))
    (Fa : C87.ChartSpace n → ℂ) (hFa : MemLp Fa 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (G_tot_sch T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hGt : ∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b))
    (hT : ∀ b, ContDiff ℝ ∞ (T_Gtot b) ∧ HasCompactSupport (T_Gtot b))
    (a : Iout) :
    IntegrableOn (fun y => Fa y * starRingEnd ℂ
      ((∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
            T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) +
        (∑ b : FormIdx n p q, (S_mat a b * atd y) *
          (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
            T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) +
        (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
          (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
            T_tan r δ m χtd (fun w => DTantd i w a b *
              BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) +
        (∑ b : FormIdx n p q,
          (DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
            T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y))))
      (C83.W9.HalfSpaceOpen n) volume := by
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hcd_p : ∀ μ (G : C87.ChartSpace n → ℂ), ContDiff ℝ ∞ G → HasCompactSupport G →
      ContDiff ℝ ∞ (C87.partialChart μ G) ∧ HasCompactSupport (C87.partialChart μ G) :=
    fun μ G hG_cd hG_cs =>
      ⟨(hG_cd.fderiv_right (by simp)).clm_apply contDiff_const,
        HasCompactSupport.of_support_subset_isCompact hG_cs.isCompact fun w hw => by
          by_contra hnot
          have hev0 : G =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport G)ᶜ, (isClosed_tsupport G).isOpen_compl.mem_nhds hnot,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
          exact hw (by simp [C87.partialChart, hev0.fderiv_eq])⟩
  have hm1 : ∀ i b, MemLp (fun y => DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
      T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun i b => by
    have hpd := hcd_p ⟨i.1, by have := i.isLt; omega⟩ _ (hGt b).1 (hGt b).2
    have hTpd := hcd_p ⟨i.1, by have := i.isLt; omega⟩ _ (hT b).1 (hT b).2
    have h1 : MemLp (BoundaryCoords.chartTanDeriv i (T_Gtot b)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (hTpd.1.continuous.memLp_of_hasCompactSupport hTpd.2 : MemLp _ 2 volume).restrict _
    have h2 : MemLp (fun w => (χtd w : ℂ) * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs ((hpd.1.continuous.memLp_of_hasCompactSupport hpd.2 : MemLp _ 2 volume).restrict _)
    exact memLp_mul_bounded (hDT_cd _ _ _) (hDT_cs _ _ _)
      (h1.sub (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ h2).1))
  have hm2 : ∀ b, MemLp (fun y => (S_mat a b * atd y) * (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
      T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b => by
    have hpd := hcd_p (C87.chartNormalIdx S.hn) _ (hGt b).1 (hGt b).2
    have hTpd := hcd_p (C87.chartNormalIdx S.hn) _ (hT b).1 (hT b).2
    have h1 : MemLp (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (hTpd.1.continuous.memLp_of_hasCompactSupport hTpd.2 : MemLp _ 2 volume).restrict _
    have h2 : MemLp (fun w => (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs ((hpd.1.continuous.memLp_of_hasCompactSupport hpd.2 : MemLp _ 2 volume).restrict _)
    exact memLp_mul_bounded (contDiff_const.mul hatd_cd) hatd_cs.mul_left
      (h1.sub (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ h2).1))
  have hm3 : ∀ i b, MemLp (fun y => DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
      T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun i b => by
    have hpd := hcd_p ⟨i.1, by have := i.isLt; omega⟩ _ (hGt b).1 (hGt b).2
    have h1 : MemLp (fun w => (χtd w : ℂ) * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs ((hpd.1.continuous.memLp_of_hasCompactSupport hpd.2 : MemLp _ 2 volume).restrict _)
    have h2 : MemLp (fun w => (χtd w : ℂ) * (DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (memLp_mul_bounded (hDT_cd _ _ _) (hDT_cs _ _ _) h1).ae_eq (Filter.Eventually.of_forall fun w => by ring)
    exact (memLp_mul_bounded (hDT_cd _ _ _) (hDT_cs _ _ _)
      (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ h1).1)).sub
      (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ h2).1)
  have hm4 : ∀ b, MemLp (fun y => DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
      T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b => by
    have h1 : MemLp (fun w => (χtd w : ℂ) * G_tot_sch b w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs (((hGt b).1.continuous.memLp_of_hasCompactSupport (hGt b).2 : MemLp _ 2 volume).restrict _)
    have h2 : MemLp (fun w => (χtd w : ℂ) * (DZerotd w a b * G_tot_sch b w)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (memLp_mul_bounded (hDZ_cd _ _) (hDZ_cs _ _) h1).ae_eq (Filter.Eventually.of_forall fun w => by ring)
    exact (memLp_mul_bounded (hDZ_cd _ _) (hDZ_cs _ _)
      (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ h1).1)).sub
      (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ h2).1)
  have hm1s : ∀ i, MemLp (fun y => ∑ b : FormIdx n p q,
      DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
        T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun i =>
    memLp_sum Finset.univ _ fun b _ => hm1 i b
  have hm1ss : MemLp (fun y => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
      DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
        T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun i _ => hm1s i
  have hm2s : MemLp (fun y => ∑ b : FormIdx n p q, (S_mat a b * atd y) *
      (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
        T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun b _ => hm2 b
  have hm3s : ∀ i, MemLp (fun y => ∑ b : FormIdx n p q,
      (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
        T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun i =>
    memLp_sum Finset.univ _ fun b _ => hm3 i b
  have hm3ss : MemLp (fun y => ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
      (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
        T_tan r δ m χtd (fun w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun i _ => hm3s i
  have hm4s : MemLp (fun y => ∑ b : FormIdx n p q,
      (DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
        T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ fun b _ => hm4 b
  have hmem_tz := ((hm1ss.add hm2s).add hm3ss).add hm4s
  exact hFa.integrable_mul (hmem_tz.star.ae_eq (Filter.Eventually.of_forall fun _ => by
    simp only [Pi.star_apply, Pi.add_apply, Complex.star_def]))

private lemma evalFirstOrderOp_comm_T_tan_adjoint_pairing_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (hq1 : 1 ≤ q) (r_prev r ε : ℝ) (m : ℕ) (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (χtd κtd_fn κtd_inv : C87.ChartSpace n → ℝ)
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (hκi_cd : ContDiff ℝ ∞ κtd_inv) (hκi_cs : HasCompactSupport κtd_inv)
    (hκ_inv_eq : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1)
    (atd atd_inv : C87.ChartSpace n → ℂ)
    (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    (hatdi_cd : ContDiff ℝ ∞ atd_inv) (hatdi_cs : HasCompactSupport atd_inv)
    (hatd_inv_eq : ∀ y : C87.ChartSpace n, (χtd y : ℂ) * (atd y * atd_inv y) = (χtd y : ℂ))
    {Iout : Type} [Fintype Iout]
    (S_mat : Matrix Iout (FormIdx n p q) ℂ)
    (DTantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (DZerotd : C87.ChartSpace n → Matrix Iout (FormIdx n p q) ℂ)
    (hDT_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => DTantd i y a b))
    (hDT_cs : ∀ i a b, HasCompactSupport (fun y => DTantd i y a b))
    (hDZ_cd : ∀ a b, ContDiff ℝ ∞ (fun y => DZerotd y a b))
    (hDZ_cs : ∀ a b, HasCompactSupport (fun y => DZerotd y a b))
    (data : BoundaryCoords.ChartDiffData n p q)
    (hS : 1 ≤ q → data.S1.conjTranspose * data.S1 + data.S2.conjTranspose * data.S2 = 1)
    (D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (hD1T_cd : ∀ i a' b, ContDiff ℝ ∞ (fun y => D1Tantd i y a' b))
    (hD1T_cs : ∀ i a' b, HasCompactSupport (fun y => D1Tantd i y a' b))
    (hD1Z_cd : ∀ a' b, ContDiff ℝ ∞ (fun y => D1Zerotd y a' b))
    (hD1Z_cs : ∀ a' b, HasCompactSupport (fun y => D1Zerotd y a' b))
    (D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (hD2T_cd : ∀ i a'' b, ContDiff ℝ ∞ (fun y => D2Tantd i y a'' b))
    (hD2T_cs : ∀ i a'' b, HasCompactSupport (fun y => D2Tantd i y a'' b))
    (hD2Z_cd : ∀ a'' b, ContDiff ℝ ∞ (fun y => D2Zerotd y a'' b))
    (hD2Z_cs : ∀ a'' b, HasCompactSupport (fun y => D2Zerotd y a'' b)) :
    ∃ C_dir C_low : ℝ, 0 ≤ C_dir ∧ 0 ≤ C_low ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ (F : Iout → C87.ChartSpace n → ℂ)
        (G_Φ G_W G_tot_sch T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ),
        (∀ a, SliceCCInfOnHalfSpace (F a) ∧ MemLp (F a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
        (∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b)) →
        (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
        (∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b)) →
        (∀ b, ContDiff ℝ ∞ (T_Gtot b) ∧ HasCompactSupport (T_Gtot b)) →
        (∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m χtd (G_W b) y) →
        (∀ b y, y.2 < 0 → G_tot_sch b y = (κtd_fn y : ℂ) * G_Φ b y) →
        (∀ b y, y.2 < 0 → T_Gtot b y = T_tan r δ m χtd (G_tot_sch b) y) →
        (∀ b y, y ∉ tsupport χtd → T_Gtot b y = 0) →
        ∀ a : Iout,
          |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
              ((κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd
                  (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y -
                T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
                  evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y) ∂volume).re| ≤
            τ * (∑ a' : FormIdx n p (q + 1),
                    normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
                  ∑ a'' : FormIdx n p (q - 1),
                    normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
              ((4 * τ)⁻¹ * C_dir + C_low) *
                (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
                  ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) := by
  have hr_le : r ≤ r_prev + ε := by linarith
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  have htot_le : r + (r - r_prev) ≤ (2 * m : ℝ) := by linarith
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  have hκiC_cd : ContDiff ℝ ∞ (fun z => (κtd_inv z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκi_cd
  have hκiC_cs : HasCompactSupport (fun z => (κtd_inv z : ℂ)) := hκi_cs.comp_left Complex.ofReal_zero
  let dκ : C87.ChartSpace n → ℂ := BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_fn z : ℂ))
  let dκ_tan : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i =>
    BoundaryCoords.chartTanDeriv i (fun z => (κtd_fn z : ℂ))
  let dκi : C87.ChartSpace n → ℂ := BoundaryCoords.chartNormDeriv S.hn (fun z => (κtd_inv z : ℂ))
  let dκi_tan : Fin (2 * n - 1) → C87.ChartSpace n → ℂ := fun i =>
    BoundaryCoords.chartTanDeriv i (fun z => (κtd_inv z : ℂ))
  have hdκ_cd : ContDiff ℝ ∞ dκ := (hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdκt_cd : ∀ i, ContDiff ℝ ∞ (dκ_tan i) := fun i => (hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdκi_cd : ContDiff ℝ ∞ dκi := (hκiC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdκit_cd : ∀ i, ContDiff ℝ ∞ (dκi_tan i) := fun i => (hκiC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdκ_cs : HasCompactSupport dκ :=
    HasCompactSupport.of_support_subset_isCompact hκC_cs.isCompact fun w hw => by
      by_contra hnot
      have hev0 : (fun z => (κtd_fn z : ℂ)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (fun z => (κtd_fn z : ℂ)))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun z hz => image_eq_zero_of_notMem_tsupport (f := fun w => (κtd_fn w : ℂ)) hz⟩
      exact hw (by simp [dκ, BoundaryCoords.chartNormDeriv, C87.partialChart, hev0.fderiv_eq])
  have hdκt_cs : ∀ i, HasCompactSupport (dκ_tan i) := fun i =>
    HasCompactSupport.of_support_subset_isCompact hκC_cs.isCompact fun w hw => by
      by_contra hnot
      have hev0 : (fun z => (κtd_fn z : ℂ)) =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport (fun z => (κtd_fn z : ℂ)))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun z hz => image_eq_zero_of_notMem_tsupport (f := fun w => (κtd_fn w : ℂ)) hz⟩
      exact hw (by simp [dκ_tan, BoundaryCoords.chartTanDeriv, C87.partialChart, hev0.fderiv_eq])
  let ψ_p1_n : Iout → FormIdx n p q → C87.ChartSpace n → ℂ := fun a b y =>
    (κtd_fn y : ℂ) * atd y * S_mat a b * dκi y
  let ψ_p1_t : Fin (2 * n - 1) → Iout → FormIdx n p q → C87.ChartSpace n → ℂ := fun i a b y =>
    (κtd_fn y : ℂ) * DTantd i y a b * dκi_tan i y
  have hp1n_ex : ∀ p_idx : Iout × FormIdx n p q, ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ {F G f : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        (∀ y : C87.ChartSpace n, y.2 < 0 →
          G y = ((χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ))) * TangentialBesselOp.tanBesselL2 r δ m f y) →
        |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
            ((ψ_p1_n p_idx.1 p_idx.2 y * (χtd y : ℂ)) * TangentialBesselOp.tanBesselL2 r δ m G y) ∂volume).re| ≤
          τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m f) := fun p_idx =>
    toReal_inner_halfSpace_ratio_mul_tanBessel r_prev r r m hrp_le hm hm htot_le
      (fun y => ψ_p1_n p_idx.1 p_idx.2 y * (χtd y : ℂ))
      (fun y => (χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ)))
      (((hκC_cd.mul hatd_cd).mul contDiff_const).mul hdκi_cd |>.mul hχC_cd)
      hχC_cs.mul_left (hχC_cd.mul (hκC_cd.mul hχC_cd)) hχC_cs.mul_right
  choose Cp1n hCp1n0 hp1n using hp1n_ex
  have hp1t_ex : ∀ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ {F G f : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        (∀ y : C87.ChartSpace n, y.2 < 0 →
          G y = ((χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ))) * TangentialBesselOp.tanBesselL2 r δ m f y) →
        |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
            ((ψ_p1_t p_idx.1 p_idx.2.1 p_idx.2.2 y * (χtd y : ℂ)) * TangentialBesselOp.tanBesselL2 r δ m G y) ∂volume).re| ≤
          τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m f) := fun p_idx =>
    toReal_inner_halfSpace_ratio_mul_tanBessel r_prev r r m hrp_le hm hm htot_le
      (fun y => ψ_p1_t p_idx.1 p_idx.2.1 p_idx.2.2 y * (χtd y : ℂ))
      (fun y => (χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ)))
      (((hκC_cd.mul (hDT_cd _ _ _)).mul (hdκit_cd _)).mul hχC_cd)
      hχC_cs.mul_left (hχC_cd.mul (hκC_cd.mul hχC_cd)) hχC_cs.mul_right
  choose Cp1t hCp1t0 hp1t using hp1t_ex
  let ϕ_p2_n : Iout → FormIdx n p q → C87.ChartSpace n → ℂ := fun a b w =>
    (χtd w : ℂ) * (atd w * S_mat a b * dκ w * (χtd w : ℂ))
  let ϕ_p2_t : Fin (2 * n - 1) → Iout → FormIdx n p q → C87.ChartSpace n → ℂ := fun i a b w =>
    (χtd w : ℂ) * (DTantd i w a b * dκ_tan i w * (χtd w : ℂ))
  have hp2n_ex : ∀ p_idx : Iout × FormIdx n p q, ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ {F G f : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        (∀ y : C87.ChartSpace n, y.2 < 0 → G y = ϕ_p2_n p_idx.1 p_idx.2 y * TangentialBesselOp.tanBesselL2 r δ m f y) →
        |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
            ((χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m G y) ∂volume).re| ≤
          τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m f) := fun p_idx =>
    toReal_inner_halfSpace_ratio_mul_tanBessel r_prev r r m hrp_le hm hm htot_le
      (fun y => (χtd y : ℂ)) (ϕ_p2_n p_idx.1 p_idx.2) hχC_cd hχC_cs
      (hχC_cd.mul (((hatd_cd.mul contDiff_const).mul hdκ_cd).mul hχC_cd)) hχC_cs.mul_right
  choose Cp2n hCp2n0 hp2n using hp2n_ex
  have hp2t_ex : ∀ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
      ∀ {F G f : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace G → MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        SliceCCInfOnHalfSpace f → MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        (∀ y : C87.ChartSpace n, y.2 < 0 → G y = ϕ_p2_t p_idx.1 p_idx.2.1 p_idx.2.2 y * TangentialBesselOp.tanBesselL2 r δ m f y) →
        |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
            ((χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m G y) ∂volume).re| ≤
          τ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            (4 * τ)⁻¹ * C * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m f) := fun p_idx =>
    toReal_inner_halfSpace_ratio_mul_tanBessel r_prev r r m hrp_le hm hm htot_le
      (fun y => (χtd y : ℂ)) (ϕ_p2_t p_idx.1 p_idx.2.1 p_idx.2.2) hχC_cd hχC_cs
      (hχC_cd.mul (((hDT_cd _ _ _).mul (hdκt_cd _)).mul hχC_cd)) hχC_cs.mul_right
  choose Cp2t hCp2t0 hp2t using hp2t_ex
  obtain ⟨Ctz, hCtz0, htz⟩ := evalFirstOrderOp_pairing_tan_zero_comm_le S r_prev r ε m hrp_le hre_le hr_lo hr_hi hε0 hε1
    χtd κtd_fn hχtd_cd hχtd_cs hκ_cd hκ_cs atd hatd_cd hatd_cs S_mat DTantd DZerotd hDT_cd hDT_cs hDZ_cd hDZ_cs
  obtain ⟨Cd_n, Cl_n, hCdn0, hCln0, hnorm⟩ := evalFirstOrderOp_pairing_norm_comm_le S hq1 r_prev r ε m
    hrp_le hre_le hr_lo hr_hi hε0 hε1 χtd κtd_fn hχtd_cd hχtd_cs hκ_cd hκ_cs atd atd_inv
    hatd_cd hatd_cs hatdi_cd hatdi_cs hatd_inv_eq S_mat data hS D1Tantd D1Zerotd hD1T_cd hD1T_cs hD1Z_cd hD1Z_cs
    D2Tantd D2Zerotd hD2T_cd hD2T_cs hD2Z_cd hD2Z_cs
  obtain ⟨Cχ_hi, hCχ_hi0, hCχ_hi⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs (r + (r - r_prev)) m htot_le
  let Nq_i : ℝ := 2 * (Fintype.card (FormIdx n p q) : ℝ) +
    2 * (Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ)
  let Cp12_sum : ℝ := (∑ p_idx : Iout × FormIdx n p q, Cp1n p_idx) +
    (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp1t p_idx) +
    (∑ p_idx : Iout × FormIdx n p q, Cp2n p_idx) +
    (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp2t p_idx)
  let C_low_res : ℝ := Ctz + Cl_n + Nq_i + (4 : ℝ)⁻¹ * Cp12_sum * Cχ_hi
  have hCp12_nn : 0 ≤ Cp12_sum :=
    add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => hCp1n0 _) (Finset.sum_nonneg fun _ _ => hCp1t0 _))
      (Finset.sum_nonneg fun _ _ => hCp2n0 _)) (Finset.sum_nonneg fun _ _ => hCp2t0 _)
  have hClow_nn : 0 ≤ C_low_res := by dsimp only [C_low_res]; positivity
  refine ⟨Cd_n, C_low_res, hCdn0, hClow_nn,
    fun {δ} hδ {τ} hτ F G_Φ G_W G_tot_sch T_Gtot hF hGΦ hGW hGt hT hΦ_eq hGt_eq hT_eq hT_out a => ?_⟩
  let H_open : Set (C87.ChartSpace n) := {w | w.2 < 0}
  have hH_open : IsOpen H_open := isOpen_lt continuous_snd continuous_const
  let rem_p1_n : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y =>
    (ψ_p1_n a b y * (χtd y : ℂ)) * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch b w) y
  let rem_p1_t : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx y =>
    (ψ_p1_t p_idx.1 a p_idx.2 y * (χtd y : ℂ)) *
      TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch p_idx.2 w) y
  let sl_n_sch : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
    (χtd w : ℂ) * (atd w * S_mat a b * dκ w) * G_Φ b w
  let sl_t_sch : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx w =>
    (χtd w : ℂ) * (DTantd p_idx.1 w a p_idx.2 * dκ_tan p_idx.1 w) * G_Φ p_idx.2 w
  have hsl_n_prop : ∀ b, ContDiff ℝ ∞ (sl_n_sch b) ∧ HasCompactSupport (sl_n_sch b) := fun b =>
    ⟨(hχC_cd.mul ((hatd_cd.mul contDiff_const).mul hdκ_cd)).mul (hGΦ b).1,
      (hχC_cs.mul_right).mul_right⟩
  have hsl_t_prop : ∀ p_idx, ContDiff ℝ ∞ (sl_t_sch p_idx) ∧ HasCompactSupport (sl_t_sch p_idx) := fun p_idx =>
    ⟨(hχC_cd.mul ((hDT_cd _ _ _).mul (hdκt_cd _))).mul (hGΦ p_idx.2).1,
      (hχC_cs.mul_right).mul_right⟩
  let rem_p2_n : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y =>
    (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (sl_n_sch b) y
  let rem_p2_t : Fin (2 * n - 1) × FormIdx n p q → C87.ChartSpace n → ℂ := fun p_idx y =>
    (χtd y : ℂ) * TangentialBesselOp.tanBesselL2 r δ m (sl_t_sch p_idx) y
  let rem_tz : C87.ChartSpace n → ℂ := fun y =>
    (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
        DTantd i y a b * (BoundaryCoords.chartTanDeriv i (T_Gtot b) y -
          T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y)) +
      (∑ b : FormIdx n p q, (S_mat a b * atd y) *
        (BoundaryCoords.chartNormDeriv S.hn (T_Gtot b) y -
          T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y)) +
      (∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p q,
        (DTantd i y a b * T_tan r δ m χtd (BoundaryCoords.chartTanDeriv i (G_tot_sch b)) y -
          T_tan r δ m χtd (fun w => DTantd i w a b *
            BoundaryCoords.chartTanDeriv i (G_tot_sch b) w) y)) +
      (∑ b : FormIdx n p q,
        (DZerotd y a b * T_tan r δ m χtd (G_tot_sch b) y -
          T_tan r δ m χtd (fun w => DZerotd w a b * G_tot_sch b w) y))
  let rem_norm : C87.ChartSpace n → ℂ := fun y =>
    ∑ b : FormIdx n p q,
      (S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
        T_tan r δ m χtd (fun w => S_mat a b * atd w *
          BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y)
  have hdiff_eq : ∀ y : C87.ChartSpace n, y.2 < 0 →
      (κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd
          (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y -
        T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
          evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y =
      ((∑ b : FormIdx n p q, rem_p1_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p1_t p_idx y)) +
        ((∑ b : FormIdx n p q, rem_p2_n b y) + (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, rem_p2_t p_idx y)) +
        (rem_tz y + rem_norm y) := fun y hy =>
    evalFirstOrderOp_comm_T_tan_adjoint_diff_eq S r δ m hδ hm χtd κtd_fn κtd_inv
      hχtd_cd hχtd_cs hκ_cd hκ_cs hκi_cd hκi_cs hκ_inv_eq atd hatd_cd hatd_cs
      S_mat DTantd DZerotd hDT_cd hDT_cs hDZ_cd hDZ_cs G_Φ G_tot_sch T_Gtot
      hGΦ hGt hT hGt_eq hT_eq hT_out a hy
  have hi_p1n : ∀ b, IntegrableOn (fun y => F a y * starRingEnd ℂ (rem_p1_n b y))
      (C83.W9.HalfSpaceOpen n) volume := fun b => by
    have hm1 : MemLp (fun w => (χtd w : ℂ) * G_tot_sch b w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs (((hGt b).1.continuous.memLp_of_hasCompactSupport (hGt b).2 : MemLp _ 2 volume).restrict _)
    have hψ_cd : ContDiff ℝ ∞ (fun y => ψ_p1_n a b y * (χtd y : ℂ)) :=
      (((hκC_cd.mul hatd_cd).mul (contDiff_const (c := S_mat a b))).mul hdκi_cd).mul hχC_cd
    have ht := memLp_mul_bounded hψ_cd hχC_cs.mul_left (memLp_tanBesselL2_halfSpace r m hm hδ hm1).1
    exact (hF a).2.integrable_mul (ht.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [rem_p1_n]))
  have hi_p1t : ∀ p_idx, IntegrableOn (fun y => F a y * starRingEnd ℂ (rem_p1_t p_idx y))
      (C83.W9.HalfSpaceOpen n) volume := fun p_idx => by
    have hm1 : MemLp (fun w => (χtd w : ℂ) * G_tot_sch p_idx.2 w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs (((hGt p_idx.2).1.continuous.memLp_of_hasCompactSupport (hGt p_idx.2).2 : MemLp _ 2 volume).restrict _)
    have hψ_cd : ContDiff ℝ ∞ (fun y => ψ_p1_t p_idx.1 a p_idx.2 y * (χtd y : ℂ)) :=
      (((hκC_cd.mul (hDT_cd p_idx.1 a p_idx.2)).mul (hdκit_cd p_idx.1)).mul hχC_cd)
    have ht := memLp_mul_bounded hψ_cd hχC_cs.mul_left (memLp_tanBesselL2_halfSpace r m hm hδ hm1).1
    exact (hF a).2.integrable_mul (ht.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [rem_p1_t]))
  have hi_p2n : ∀ b, IntegrableOn (fun y => F a y * starRingEnd ℂ (rem_p2_n b y))
      (C83.W9.HalfSpaceOpen n) volume := fun b => by
    have hm1 : MemLp (sl_n_sch b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hsl_n_prop b).1.continuous.memLp_of_hasCompactSupport (hsl_n_prop b).2 : MemLp _ 2 volume).restrict _
    have ht := memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm1).1
    exact (hF a).2.integrable_mul (ht.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [rem_p2_n]))
  have hi_p2t : ∀ p_idx, IntegrableOn (fun y => F a y * starRingEnd ℂ (rem_p2_t p_idx y))
      (C83.W9.HalfSpaceOpen n) volume := fun p_idx => by
    have hm1 : MemLp (sl_t_sch p_idx) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hsl_t_prop p_idx).1.continuous.memLp_of_hasCompactSupport (hsl_t_prop p_idx).2 : MemLp _ 2 volume).restrict _
    have ht := memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ hm1).1
    exact (hF a).2.integrable_mul (ht.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [rem_p2_t]))
  have hi_tz : IntegrableOn (fun y => F a y * starRingEnd ℂ (rem_tz y)) (C83.W9.HalfSpaceOpen n) volume :=
    evalFirstOrderOp_comm_T_tan_adjoint_hi_tz S r δ m hδ hm χtd hχtd_cd hχtd_cs
      atd hatd_cd hatd_cs S_mat DTantd DZerotd hDT_cd hDT_cs hDZ_cd hDZ_cs
      (F a) (hF a).2 G_tot_sch T_Gtot hGt hT a
  have hi_norm : IntegrableOn (fun y => F a y * starRingEnd ℂ (rem_norm y))
      (C83.W9.HalfSpaceOpen n) volume := by
    have hm_b : ∀ b, MemLp (fun y => S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y -
        T_tan r δ m χtd (fun w => S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun b => by
      have hnd_cd : ContDiff ℝ ∞ (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) :=
        ((hGt b).1.fderiv_right (by simp)).clm_apply contDiff_const
      have hnd_cs : HasCompactSupport (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) :=
        HasCompactSupport.of_support_subset_isCompact (hGt b).2.isCompact fun w hw => by
          by_contra hnot
          have hev0 : G_tot_sch b =ᶠ[𝓝 w] fun _ => (0 : ℂ) :=
            Filter.eventuallyEq_iff_exists_mem.mpr
              ⟨(tsupport (G_tot_sch b))ᶜ, (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
                fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
          exact hw (by simp [BoundaryCoords.chartNormDeriv, C87.partialChart, hev0.fderiv_eq])
      have h1 : MemLp (fun w => (χtd w : ℂ) * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) 2
          (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
        memLp_mul_bounded hχC_cd hχC_cs ((hnd_cd.continuous.memLp_of_hasCompactSupport hnd_cs : MemLp _ 2 volume).restrict _)
      have h2 : MemLp (fun w => (χtd w : ℂ) * (S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w)) 2
          (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
        (memLp_mul_bounded (contDiff_const.mul hatd_cd) hatd_cs.mul_left h1).ae_eq (Filter.Eventually.of_forall fun w => by ring)
      exact (memLp_mul_bounded (contDiff_const.mul hatd_cd) hatd_cs.mul_left
        (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ h1).1)).sub
        (memLp_mul_bounded hχC_cd hχC_cs (memLp_tanBesselL2_halfSpace r m hm hδ h2).1)
    exact (hF a).2.integrable_mul
      ((memLp_sum Finset.univ (fun b y => S_mat a b * atd y * T_tan r δ m χtd (BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b)) y - T_tan r δ m χtd (fun w => S_mat a b * atd w * BoundaryCoords.chartNormDeriv S.hn (G_tot_sch b) w) y) fun b _ => hm_b b).star.ae_eq (Filter.Eventually.of_forall fun _ => by simp [rem_norm]))
  have hS_p1n : IntegrableOn (fun y => ∑ b : FormIdx n p q, F a y * starRingEnd ℂ (rem_p1_n b y))
      (C83.W9.HalfSpaceOpen n) volume := integrable_finsetSum Finset.univ fun b _ => hi_p1n b
  have hS_p1t : IntegrableOn (fun y => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (rem_p1_t p_idx y))
      (C83.W9.HalfSpaceOpen n) volume := integrable_finsetSum Finset.univ fun p_idx _ => hi_p1t p_idx
  have hS_p2n : IntegrableOn (fun y => ∑ b : FormIdx n p q, F a y * starRingEnd ℂ (rem_p2_n b y))
      (C83.W9.HalfSpaceOpen n) volume := integrable_finsetSum Finset.univ fun b _ => hi_p2n b
  have hS_p2t : IntegrableOn (fun y => ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (rem_p2_t p_idx y))
      (C83.W9.HalfSpaceOpen n) volume := integrable_finsetSum Finset.univ fun p_idx _ => hi_p2t p_idx
  have hsplit_int :
      (∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
          ((κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd
              (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y -
            T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
              evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y) ∂volume) =
      (∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_n b y) ∂volume) +
        (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_t p_idx y) ∂volume) +
        ((∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_n b y) ∂volume) +
        (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_t p_idx y) ∂volume)) +
        ((∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_tz y) ∂volume) +
        (∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_norm y) ∂volume)) := by
    have hcongr :
        (∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ
            ((κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd S_mat DTantd DZerotd
                (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y -
              T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
                evalFirstOrderOp S.hn atd S_mat DTantd DZerotd G_Φ a w) y) ∂volume) =
        ∫ y in C83.W9.HalfSpaceOpen n,
          ((∑ b : FormIdx n p q, F a y * starRingEnd ℂ (rem_p1_n b y)) +
            (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (rem_p1_t p_idx y))) +
          ((∑ b : FormIdx n p q, F a y * starRingEnd ℂ (rem_p2_n b y)) +
            (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (rem_p2_t p_idx y))) +
          (F a y * starRingEnd ℂ (rem_tz y) + F a y * starRingEnd ℂ (rem_norm y)) ∂volume := by
      refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
      rw [hdiff_eq y hy]
      simp only [map_add, map_sum, mul_add, Finset.mul_sum]
    have hS12 : IntegrableOn (fun y => (∑ b : FormIdx n p q, F a y * starRingEnd ℂ (rem_p1_n b y)) +
        (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (rem_p1_t p_idx y)))
        (C83.W9.HalfSpaceOpen n) volume := hS_p1n.add hS_p1t
    have hS34 : IntegrableOn (fun y => (∑ b : FormIdx n p q, F a y * starRingEnd ℂ (rem_p2_n b y)) +
        (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (rem_p2_t p_idx y)))
        (C83.W9.HalfSpaceOpen n) volume := hS_p2n.add hS_p2t
    have hS1234 : IntegrableOn (fun y =>
        ((∑ b : FormIdx n p q, F a y * starRingEnd ℂ (rem_p1_n b y)) +
          (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (rem_p1_t p_idx y))) +
        ((∑ b : FormIdx n p q, F a y * starRingEnd ℂ (rem_p2_n b y)) +
          (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, F a y * starRingEnd ℂ (rem_p2_t p_idx y))))
        (C83.W9.HalfSpaceOpen n) volume := hS12.add hS34
    have hS56 : IntegrableOn (fun y => F a y * starRingEnd ℂ (rem_tz y) + F a y * starRingEnd ℂ (rem_norm y))
        (C83.W9.HalfSpaceOpen n) volume := hi_tz.add hi_norm
    rw [hcongr, integral_add hS1234 hS56, integral_add hS12 hS34,
      integral_add hS_p1n hS_p1t, integral_add hS_p2n hS_p2t, integral_add hi_tz hi_norm,
      integral_finsetSum Finset.univ fun b _ => hi_p1n b,
      integral_finsetSum Finset.univ fun p_idx _ => hi_p1t p_idx,
      integral_finsetSum Finset.univ fun b _ => hi_p2n b,
      integral_finsetSum Finset.univ fun p_idx _ => hi_p2t p_idx]
  rw [hsplit_int, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re]
  have hgt_eq' : ∀ b y, y.2 < 0 → (χtd y : ℂ) * G_tot_sch b y =
      ((χtd y : ℂ) * ((κtd_fn y : ℂ) * (χtd y : ℂ))) * TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W b z) y :=
    fun b y hy => by rw [hGt_eq b y hy, hΦ_eq b y hy]; simp only [T_tan]; ring
  have h41 : (4 * (1 : ℝ))⁻¹ = (4 : ℝ)⁻¹ := by norm_num
  have hb_p1n :
      |(∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_n b y) ∂volume).re| ≤
        (Fintype.card (FormIdx n p q) : ℝ) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ((4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Cp1n p_idx) * Cχ_hi) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b : FormIdx n p q, |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_n b y) ∂volume).re|
        ≤ ∑ b : FormIdx n p q, (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            (4 : ℝ)⁻¹ * (Cp1n (a, b) * Cχ_hi) * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hGf_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGW b).1) hχC_cs.mul_right
          have hGf_mem : MemLp (fun z => (χtd z : ℂ) * G_W b z) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs (((hGW b).1.continuous.memLp_of_hasCompactSupport (hGW b).2 : MemLp _ 2 volume).restrict _)
          have hGtot_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGt b).1) hχC_cs.mul_right
          have hGtot_mem : MemLp (fun w => (χtd w : ℂ) * G_tot_sch b w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs (((hGt b).1.continuous.memLp_of_hasCompactSupport (hGt b).2 : MemLp _ 2 volume).restrict _)
          have hb := hp1n (a, b) hδ (τ := 1) zero_lt_one (hF a).1 (hF a).2 hGtot_sl hGtot_mem hGf_sl hGf_mem (hgt_eq' b)
          rw [one_mul, h41] at hb
          have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport (hGW b).1 (hGW b).2
          have hGW_mem : MemLp (G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hGW b).1.continuous.memLp_of_hasCompactSupport (hGW b).2 : MemLp _ 2 volume).restrict _
          have hχ_b : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W b z)) ≤
              Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) :=
            (hCχ_hi hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ_hi0)
          exact hb.trans (add_le_add le_rfl (by
            calc (4 : ℝ)⁻¹ * Cp1n (a, b) *
                  normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W b z))
                ≤ (4 : ℝ)⁻¹ * Cp1n (a, b) * (Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) :=
                  mul_le_mul_of_nonneg_left hχ_b (mul_nonneg (by norm_num) (hCp1n0 _))
              _ = _ := by ring))
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          refine add_le_add le_rfl ?_
          calc ∑ b : FormIdx n p q, (4 : ℝ)⁻¹ * (Cp1n (a, b) * Cχ_hi) *
                  normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))
              ≤ (∑ b : FormIdx n p q, (4 : ℝ)⁻¹ * (Cp1n (a, b) * Cχ_hi)) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum
                    (f := fun c : FormIdx n p q => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                    (fun _ _ => normSqH_nonneg _) (Finset.mem_univ b))
                  (mul_nonneg (by norm_num) (mul_nonneg (hCp1n0 _) hCχ_hi0))
            _ ≤ ((4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Cp1n p_idx) * Cχ_hi) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hCχ_hi0
                rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => Cp1n p_idx)]
                exact Finset.single_le_sum (f := fun a' => ∑ b, Cp1n (a', b))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => hCp1n0 _) (Finset.mem_univ a)
  have hb_p1t :
      |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_t p_idx y) ∂volume).re| ≤
        (Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ((4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp1t p_idx) * Cχ_hi) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_t p_idx y) ∂volume).re|
        ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              (4 : ℝ)⁻¹ * (Cp1t (p_idx.1, a, p_idx.2) * Cχ_hi) *
                normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) := by
          refine Finset.sum_le_sum fun p_idx _ => ?_
          have hGf_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGW p_idx.2).1) hχC_cs.mul_right
          have hGf_mem : MemLp (fun z => (χtd z : ℂ) * G_W p_idx.2 z) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs (((hGW p_idx.2).1.continuous.memLp_of_hasCompactSupport (hGW p_idx.2).2 : MemLp _ 2 volume).restrict _)
          have hGtot_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGt p_idx.2).1) hχC_cs.mul_right
          have hGtot_mem : MemLp (fun w => (χtd w : ℂ) * G_tot_sch p_idx.2 w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs (((hGt p_idx.2).1.continuous.memLp_of_hasCompactSupport (hGt p_idx.2).2 : MemLp _ 2 volume).restrict _)
          have hb := hp1t (p_idx.1, a, p_idx.2) hδ (τ := 1) zero_lt_one (hF a).1 (hF a).2 hGtot_sl hGtot_mem
            hGf_sl hGf_mem (hgt_eq' p_idx.2)
          rw [one_mul, h41] at hb
          have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport (hGW p_idx.2).1 (hGW p_idx.2).2
          have hGW_mem : MemLp (G_W p_idx.2) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hGW p_idx.2).1.continuous.memLp_of_hasCompactSupport (hGW p_idx.2).2 : MemLp _ 2 volume).restrict _
          have hχ_b : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m
              (fun z => (χtd z : ℂ) * G_W p_idx.2 z)) ≤
              Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2)) :=
            (hCχ_hi hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ_hi0)
          exact hb.trans (add_le_add le_rfl (by
            calc (4 : ℝ)⁻¹ * Cp1t (p_idx.1, a, p_idx.2) *
                  normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W p_idx.2 z))
                ≤ (4 : ℝ)⁻¹ * Cp1t (p_idx.1, a, p_idx.2) *
                    (Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) :=
                  mul_le_mul_of_nonneg_left hχ_b (mul_nonneg (by norm_num) (hCp1t0 _))
              _ = _ := by ring))
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            nsmul_eq_mul, Nat.cast_mul]
          refine add_le_add le_rfl ?_
          calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (4 : ℝ)⁻¹ * (Cp1t (p_idx.1, a, p_idx.2) * Cχ_hi) *
                  normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))
              ≤ (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (4 : ℝ)⁻¹ * (Cp1t (p_idx.1, a, p_idx.2) * Cχ_hi)) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun p_idx _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun c => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                    (fun _ _ => normSqH_nonneg _) (Finset.mem_univ p_idx.2))
                  (mul_nonneg (by norm_num) (mul_nonneg (hCp1t0 _) hCχ_hi0))
            _ ≤ ((4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp1t p_idx) * Cχ_hi) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hCχ_hi0
                rw [Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q => Cp1t p_idx),
                  Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => Cp1t (p_idx.1, a, p_idx.2))]
                simp_rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => Cp1t (_, p_idx))]
                refine Finset.sum_le_sum fun i _ =>
                  Finset.single_le_sum (f := fun a' => ∑ c, Cp1t (i, a', c))
                    (fun _ _ => Finset.sum_nonneg fun _ _ => hCp1t0 _) (Finset.mem_univ a)
  have hb_p2n :
      |(∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_n b y) ∂volume).re| ≤
        (Fintype.card (FormIdx n p q) : ℝ) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ((4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Cp2n p_idx) * Cχ_hi) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ b : FormIdx n p q, |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_n b y) ∂volume).re|
        ≤ ∑ b : FormIdx n p q, (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            (4 : ℝ)⁻¹ * (Cp2n (a, b) * Cχ_hi) * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hGf_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGW b).1) hχC_cs.mul_right
          have hGf_mem : MemLp (fun z => (χtd z : ℂ) * G_W b z) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs (((hGW b).1.continuous.memLp_of_hasCompactSupport (hGW b).2 : MemLp _ 2 volume).restrict _)
          have hG_sl := sliceCCInf_of_contDiff_hasCompactSupport (hsl_n_prop b).1 (hsl_n_prop b).2
          have hG_mem : MemLp (sl_n_sch b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hsl_n_prop b).1.continuous.memLp_of_hasCompactSupport (hsl_n_prop b).2 : MemLp _ 2 volume).restrict _
          have hb := hp2n (a, b) hδ (τ := 1) zero_lt_one (hF a).1 (hF a).2 hG_sl hG_mem hGf_sl hGf_mem fun y hy => by
            dsimp only [sl_n_sch, ϕ_p2_n]
            rw [hΦ_eq b y hy]; simp only [T_tan]
            rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm hGf_sl (fun _ _ => rfl) hy]
            ring
          rw [one_mul, h41] at hb
          have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport (hGW b).1 (hGW b).2
          have hGW_mem : MemLp (G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hGW b).1.continuous.memLp_of_hasCompactSupport (hGW b).2 : MemLp _ 2 volume).restrict _
          have hχ_b : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W b z)) ≤
              Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) :=
            (hCχ_hi hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ_hi0)
          exact hb.trans (add_le_add le_rfl (by
            calc (4 : ℝ)⁻¹ * Cp2n (a, b) *
                  normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W b z))
                ≤ (4 : ℝ)⁻¹ * Cp2n (a, b) * (Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))) :=
                  mul_le_mul_of_nonneg_left hχ_b (mul_nonneg (by norm_num) (hCp2n0 _))
              _ = _ := by ring))
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          refine add_le_add le_rfl ?_
          calc ∑ b : FormIdx n p q, (4 : ℝ)⁻¹ * (Cp2n (a, b) * Cχ_hi) *
                  normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))
              ≤ (∑ b : FormIdx n p q, (4 : ℝ)⁻¹ * (Cp2n (a, b) * Cχ_hi)) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum
                    (f := fun c : FormIdx n p q => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                    (fun _ _ => normSqH_nonneg _) (Finset.mem_univ b))
                  (mul_nonneg (by norm_num) (mul_nonneg (hCp2n0 _) hCχ_hi0))
            _ ≤ ((4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Cp2n p_idx) * Cχ_hi) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hCχ_hi0
                rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => Cp2n p_idx)]
                exact Finset.single_le_sum (f := fun a' => ∑ b, Cp2n (a', b))
                  (fun _ _ => Finset.sum_nonneg fun _ _ => hCp2n0 _) (Finset.mem_univ a)
  have hb_p2t :
      |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_t p_idx y) ∂volume).re| ≤
        (Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) *
            normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ((4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp2t p_idx) * Cχ_hi) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
    rw [Complex.re_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_t p_idx y) ∂volume).re|
        ≤ ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              (4 : ℝ)⁻¹ * (Cp2t (p_idx.1, a, p_idx.2) * Cχ_hi) *
                normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) := by
          refine Finset.sum_le_sum fun p_idx _ => ?_
          have hGf_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGW p_idx.2).1) hχC_cs.mul_right
          have hGf_mem : MemLp (fun z => (χtd z : ℂ) * G_W p_idx.2 z) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            memLp_mul_bounded hχC_cd hχC_cs (((hGW p_idx.2).1.continuous.memLp_of_hasCompactSupport (hGW p_idx.2).2 : MemLp _ 2 volume).restrict _)
          have hG_sl := sliceCCInf_of_contDiff_hasCompactSupport (hsl_t_prop p_idx).1 (hsl_t_prop p_idx).2
          have hG_mem : MemLp (sl_t_sch p_idx) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hsl_t_prop p_idx).1.continuous.memLp_of_hasCompactSupport (hsl_t_prop p_idx).2 : MemLp _ 2 volume).restrict _
          have hb := hp2t (p_idx.1, a, p_idx.2) hδ (τ := 1) zero_lt_one (hF a).1 (hF a).2 hG_sl hG_mem hGf_sl hGf_mem
            fun y hy => by
              dsimp only [sl_t_sch, ϕ_p2_t]
              rw [hΦ_eq p_idx.2 y hy]; simp only [T_tan]
              rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm hGf_sl (fun _ _ => rfl) hy]
              ring
          rw [one_mul, h41] at hb
          have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport (hGW p_idx.2).1 (hGW p_idx.2).2
          have hGW_mem : MemLp (G_W p_idx.2) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
            ((hGW p_idx.2).1.continuous.memLp_of_hasCompactSupport (hGW p_idx.2).2 : MemLp _ 2 volume).restrict _
          have hχ_b : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m
              (fun z => (χtd z : ℂ) * G_W p_idx.2 z)) ≤
              Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2)) :=
            (hCχ_hi hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ_hi0)
          exact hb.trans (add_le_add le_rfl (by
            calc (4 : ℝ)⁻¹ * Cp2t (p_idx.1, a, p_idx.2) *
                  normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m (fun z => (χtd z : ℂ) * G_W p_idx.2 z))
                ≤ (4 : ℝ)⁻¹ * Cp2t (p_idx.1, a, p_idx.2) *
                    (Cχ_hi * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))) :=
                  mul_le_mul_of_nonneg_left hχ_b (mul_nonneg (by norm_num) (hCp2t0 _))
              _ = _ := by ring))
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
            nsmul_eq_mul, Nat.cast_mul]
          refine add_le_add le_rfl ?_
          calc ∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (4 : ℝ)⁻¹ * (Cp2t (p_idx.1, a, p_idx.2) * Cχ_hi) *
                  normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W p_idx.2))
              ≤ (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q, (4 : ℝ)⁻¹ * (Cp2t (p_idx.1, a, p_idx.2) * Cχ_hi)) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun p_idx _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun c => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
                    (fun _ _ => normSqH_nonneg _) (Finset.mem_univ p_idx.2))
                  (mul_nonneg (by norm_num) (mul_nonneg (hCp2t0 _) hCχ_hi0))
            _ ≤ ((4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp2t p_idx) * Cχ_hi) *
                  ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) := by
                refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
                rw [← Finset.mul_sum, ← Finset.sum_mul, ← mul_assoc]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hCχ_hi0
                rw [Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q => Cp2t p_idx),
                  Fintype.sum_prod_type (f := fun p_idx : Fin (2 * n - 1) × FormIdx n p q => Cp2t (p_idx.1, a, p_idx.2))]
                simp_rw [Fintype.sum_prod_type (f := fun p_idx : Iout × FormIdx n p q => Cp2t (_, p_idx))]
                refine Finset.sum_le_sum fun i _ =>
                  Finset.single_le_sum (f := fun a' => ∑ c, Cp2t (i, a', c))
                    (fun _ _ => Finset.sum_nonneg fun _ _ => hCp2t0 _) (Finset.mem_univ a)
  have hb_tz := htz hδ F G_Φ G_W G_tot_sch T_Gtot hF hGΦ hGW hGt hT hΦ_eq hGt_eq hT_eq a
  have hb_norm := hnorm hδ hτ F G_Φ G_W G_tot_sch hF hGΦ hGW hGt hΦ_eq hGt_eq a
  have htri1 :
      |(∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_n b y) ∂volume).re +
          (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_t p_idx y) ∂volume).re +
        ((∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_n b y) ∂volume).re +
          (∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
            ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_t p_idx y) ∂volume).re) +
        ((∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_tz y) ∂volume).re +
          (∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_norm y) ∂volume).re)| ≤
      |(∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_n b y) ∂volume).re| +
        |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_t p_idx y) ∂volume).re| +
        |(∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_n b y) ∂volume).re| +
        |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_t p_idx y) ∂volume).re| +
        |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_tz y) ∂volume).re| +
        |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_norm y) ∂volume).re| := by
    have ha_tri6 : ∀ x1 x2 x3 x4 x5 x6 : ℝ,
        |x1 + x2 + (x3 + x4) + (x5 + x6)| ≤ |x1| + |x2| + |x3| + |x4| + |x5| + |x6| :=
      fun x1 x2 x3 x4 x5 x6 => by
        calc |x1 + x2 + (x3 + x4) + (x5 + x6)|
            ≤ |x1 + x2 + (x3 + x4)| + |x5 + x6| := abs_add_le _ _
          _ ≤ (|x1 + x2| + |x3 + x4|) + (|x5| + |x6|) := add_le_add (abs_add_le _ _) (abs_add_le _ _)
          _ ≤ ((|x1| + |x2|) + (|x3| + |x4|)) + (|x5| + |x6|) :=
              add_le_add (add_le_add (abs_add_le _ _) (abs_add_le _ _)) le_rfl
          _ = |x1| + |x2| + |x3| + |x4| + |x5| + |x6| := by ring
    exact ha_tri6 _ _ _ _ _ _
  have hF_nn : 0 ≤ normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) := normSqH_nonneg _
  have hG_nn : 0 ≤ ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) :=
    Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have hsum_cp12 : 0 ≤ (4 : ℝ)⁻¹ * Cp12_sum * Cχ_hi :=
    mul_nonneg (mul_nonneg (by norm_num) hCp12_nn) hCχ_hi0
  have hNqi_nn : 0 ≤ Nq_i :=
    add_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
      (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have hF_coef : Nq_i + Ctz + Cl_n ≤ C_low_res := by
    dsimp only [C_low_res]
    have h1 : Nq_i + Ctz + Cl_n ≤ Ctz + Cl_n + Nq_i := le_of_eq (by ring)
    exact h1.trans (le_add_of_nonneg_right hsum_cp12)
  have hG_coef : (4 : ℝ)⁻¹ * Cp12_sum * Cχ_hi + Ctz + Cl_n ≤ C_low_res := by
    dsimp only [C_low_res]
    have h1 : (4 : ℝ)⁻¹ * Cp12_sum * Cχ_hi + Ctz + Cl_n ≤ Ctz + Cl_n + (4 : ℝ)⁻¹ * Cp12_sum * Cχ_hi :=
      le_of_eq (by ring)
    exact h1.trans (by
      rw [add_assoc (Ctz + Cl_n), add_comm Nq_i _, ← add_assoc (Ctz + Cl_n)]
      exact le_add_of_nonneg_right hNqi_nn)
  have hsum_6 :
      |(∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_n b y) ∂volume).re| +
        |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p1_t p_idx y) ∂volume).re| +
        |(∑ b : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_n b y) ∂volume).re| +
        |(∑ p_idx : Fin (2 * n - 1) × FormIdx n p q,
          ∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_p2_t p_idx y) ∂volume).re| +
        |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_tz y) ∂volume).re| +
        |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_norm y) ∂volume).re| ≤
      τ * (∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
            ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
        (((4 * τ)⁻¹ * Cd_n + (Nq_i + Ctz + Cl_n)) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ((4 * τ)⁻¹ * Cd_n + ((4 : ℝ)⁻¹ * Cp12_sum * Cχ_hi + Ctz + Cl_n)) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
    have hb_tz' : |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_tz y) ∂volume).re| ≤
        Ctz * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := hb_tz
    have hb_norm' : |(∫ y in C83.W9.HalfSpaceOpen n, F a y * starRingEnd ℂ (rem_norm y) ∂volume).re| ≤
        τ * (∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
              ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
          ((4 * τ)⁻¹ * Cd_n + Cl_n) *
            (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := hb_norm
    have hadd6 := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hb_p1n hb_p1t) hb_p2n) hb_p2t) hb_tz') hb_norm'
    have hre_rhs :
        ((Fintype.card (FormIdx n p q) : ℝ) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            (4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Cp1n p_idx) * Cχ_hi *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) +
          ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) *
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            (4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp1t p_idx) * Cχ_hi *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) +
          ((Fintype.card (FormIdx n p q) : ℝ) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            (4 : ℝ)⁻¹ * (∑ p_idx : Iout × FormIdx n p q, Cp2n p_idx) * Cχ_hi *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) +
          ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ) *
              normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            (4 : ℝ)⁻¹ * (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp2t p_idx) * Cχ_hi *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) +
          Ctz * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) +
        (τ * (∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
            ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
          ((4 * τ)⁻¹ * Cd_n + Cl_n) *
            (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) =
        τ * (∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
            ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'')) +
          (((4 * τ)⁻¹ * Cd_n + (Nq_i + Ctz + Cl_n)) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            ((4 * τ)⁻¹ * Cd_n + ((4 : ℝ)⁻¹ * Cp12_sum * Cχ_hi + Ctz + Cl_n)) *
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
      have h_alg : ∀ (nq nqt p1n p1t p2n p2t ctz tau cdn cln chi sf sd sg : ℝ),
          ((nq * sf + (4 : ℝ)⁻¹ * p1n * chi * sg + (nqt * sf + (4 : ℝ)⁻¹ * p1t * chi * sg) +
            (nq * sf + (4 : ℝ)⁻¹ * p2n * chi * sg) + (nqt * sf + (4 : ℝ)⁻¹ * p2t * chi * sg)) +
            ctz * (sf + sg)) +
          (tau * sd + ((4 * tau)⁻¹ * cdn + cln) * (sf + sg)) =
          tau * sd + (((4 * tau)⁻¹ * cdn + ((2 * nq + 2 * nqt) + ctz + cln)) * sf +
            ((4 * tau)⁻¹ * cdn + ((4 : ℝ)⁻¹ * (p1n + p1t + p2n + p2t) * chi + ctz + cln)) * sg) :=
        fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by ring
      have hNqi_eq : Nq_i = 2 * (Fintype.card (FormIdx n p q) : ℝ) +
          2 * ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ)) := by
        dsimp only [Nq_i]; ring
      rw [hNqi_eq]
      dsimp only [Cp12_sum]
      exact h_alg (Fintype.card (FormIdx n p q) : ℝ)
        ((Fintype.card (Fin (2 * n - 1)) : ℝ) * (Fintype.card (FormIdx n p q) : ℝ))
        (∑ p_idx : Iout × FormIdx n p q, Cp1n p_idx)
        (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp1t p_idx)
        (∑ p_idx : Iout × FormIdx n p q, Cp2n p_idx)
        (∑ p_idx : Fin (2 * n - 1) × Iout × FormIdx n p q, Cp2t p_idx)
        Ctz τ Cd_n Cl_n Cχ_hi
        (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)))
        (∑ a' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a') +
          ∑ a'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a''))
        (∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))
    exact hadd6.trans (le_of_eq hre_rhs)
  have hfinal_fg :
      ((4 * τ)⁻¹ * Cd_n + (Nq_i + Ctz + Cl_n)) * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
          ((4 * τ)⁻¹ * Cd_n + ((4 : ℝ)⁻¹ * Cp12_sum * Cχ_hi + Ctz + Cl_n)) *
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)) ≤
        ((4 * τ)⁻¹ * Cd_n + C_low_res) *
          (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a)) +
            ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))) := by
    have hm1 := mul_le_mul_of_nonneg_right (add_le_add (le_rfl : (4 * τ)⁻¹ * Cd_n ≤ (4 * τ)⁻¹ * Cd_n) hF_coef) hF_nn
    have hm2 := mul_le_mul_of_nonneg_right (add_le_add (le_rfl : (4 * τ)⁻¹ * Cd_n ≤ (4 * τ)⁻¹ * Cd_n) hG_coef) hG_nn
    exact (add_le_add hm1 hm2).trans (le_of_eq (mul_add ((4 * τ)⁻¹ * Cd_n + C_low_res) _ _).symm)
  exact htri1.trans (hsum_6.trans (add_le_add le_rfl hfinal_fg))

end FirstOrderOpCommutator

section Q1Commutator

private lemma coeffIJ_smul_at {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (c : ℂ) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (z : Cn n) :
    sys.coeffIJ (fun w => c • u w) I J z = c * sys.coeffIJ u I J z := by
  change (C87.frameCoeff (fun a => sys.L a z) (c • u z)).coeff I J =
    c * (C87.frameCoeff (fun a => sys.L a z) (u z)).coeff I J
  rw [C87.frameCoeff_smul, FormFiber.coeff_smul]

private lemma coeffIJ_zero_at {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) {z : Cn n} (hz : u z = 0) :
    sys.coeffIJ u I J z = 0 := by
  change (C87.frameCoeff (fun a => sys.L a z) (u z)).coeff I J = 0
  rw [hz, C87.frameCoeff_zero, FormFiber.coeff_zero]

private lemma coeffIJ_congr_at {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {u v : PQForm n p q}
    (I : MultiIdx n p) (J : MultiIdx n q) {z : Cn n} (hz : u z = v z) :
    sys.coeffIJ u I J z = sys.coeffIJ v I J z := by
  change (C87.frameCoeff (fun a => sys.L a z) (u z)).coeff I J =
    (C87.frameCoeff (fun a => sys.L a z) (v z)).coeff I J
  rw [hz]

private lemma vanishesNormalIntrinsic_zero {n p q : ℕ} {S : C83.W9.Setting n} (z : Cn n) :
    BoundaryCoords.VanishesNormalIntrinsic S z (0 : FormFiber n p q) := by
  intro ρ Vρ _ _ om _ _ I J _
  rw [C83.W9.coframeCoeff, C87.frameCoeff_zero, FormFiber.coeff_zero]

private lemma q1_formFiber_prependBar_zero {n p q : ℕ} (I : MultiIdx n p) (k : Fin n)
    (K : MultiIdx n (q - 1)) :
    FormFiber.prependBar (0 : FormFiber n p q) I k K = 0 := by
  cases q with
  | zero =>
    rw [FormFiber.prependBar, prependCoeff_zero]
  | succ r =>
    rw [FormFiber.prependBar, prependCoeff_succ]
    by_cases hk : k ∈ K.1
    · rw [formCoeffExt_of_mem _ hk]
    · rw [formCoeffExt_of_notMem _ hk, FormFiber.coeff_zero, mul_zero]

private lemma integrableOn_mul_conj_realWeight {n : ℕ}
    {f g : C87.ChartSpace n → ℂ} {w : C87.ChartSpace n → ℝ}
    (hw_cd : ContDiff ℝ ∞ (fun z => (w z : ℂ)))
    (hw_cs : HasCompactSupport (fun z => (w z : ℂ)))
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hg : MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    IntegrableOn (fun y => (f y * starRingEnd ℂ (g y)) * (w y : ℂ))
      (C83.W9.HalfSpaceOpen n) volume := by
  have hwg : MemLp (fun y => (w y : ℂ) * g y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hw_cd hw_cs hg
  have hi0 : IntegrableOn (fun y => f y * star ((w y : ℂ) * g y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hf.integrable_mul hwg.star
  refine hi0.congr_fun (fun y _ => ?_) (measurableSet_halfSpaceOpen n)
  change f y * star ((w y : ℂ) * g y) = (f y * starRingEnd ℂ (g y)) * (w y : ℂ)
  rw [Complex.star_def, map_mul, Complex.conj_ofReal]
  ring

private lemma normSq_integrableOn {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    IntegrableOn (fun y => ‖f y‖ ^ 2) (C83.W9.HalfSpaceOpen n) volume := by
  have hi0 : IntegrableOn (fun y => f y * star (f y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hf.integrable_mul hf.star
  have hiC : IntegrableOn (fun y => Complex.ofReal (‖f y‖ ^ 2))
      (C83.W9.HalfSpaceOpen n) volume :=
    hi0.congr_fun (fun y _ => by
      change f y * star (f y) = Complex.ofReal (‖f y‖ ^ 2)
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]) (measurableSet_halfSpaceOpen n)
  exact (Complex.reCLM.integrable_comp hiC).congr (Filter.Eventually.of_forall fun y => by
    change Complex.reCLM (Complex.ofReal (‖f y‖ ^ 2)) = ‖f y‖ ^ 2
    rw [Complex.reCLM_apply, Complex.ofReal_re])

private lemma re_integral_mul_conj_realWeight {n : ℕ}
    {f : C87.ChartSpace n → ℂ} {w : C87.ChartSpace n → ℝ}
    (hInt : IntegrableOn (fun y => (f y * starRingEnd ℂ (f y)) * (w y : ℂ))
      (C83.W9.HalfSpaceOpen n) volume) :
    (∫ y in C83.W9.HalfSpaceOpen n, (f y * starRingEnd ℂ (f y)) * (w y : ℂ) ∂volume).re =
      ∫ y in C83.W9.HalfSpaceOpen n, ‖f y‖ ^ 2 * w y ∂volume := by
  have h1 : (∫ y in C83.W9.HalfSpaceOpen n, (f y * starRingEnd ℂ (f y)) * (w y : ℂ) ∂volume).re =
      Complex.reCLM (∫ y in C83.W9.HalfSpaceOpen n, (f y * starRingEnd ℂ (f y)) * (w y : ℂ) ∂volume) := rfl
  rw [h1, ← Complex.reCLM.integral_comp_comm hInt]
  refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y _ => ?_
  change (f y * starRingEnd ℂ (f y) * (w y : ℂ)).re = ‖f y‖ ^ 2 * w y
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma normSqH_eq_integral_norm_sq {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    normSqH f = ∫ y in C83.W9.HalfSpaceOpen n, ‖f y‖ ^ 2 ∂volume := by
  have hF_n_int : IntegrableOn (fun y => ‖f y‖ ^ 2) (C83.W9.HalfSpaceOpen n) volume :=
    normSq_integrableOn hf
  have h_pos_eq : (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 ∂volume) =
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ENNReal.ofReal (‖f y‖ ^ 2) ∂volume := by
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  dsimp only [normSqH]
  rw [h_pos_eq, MeasureTheory.integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun y => sq_nonneg _) hF_n_int.aestronglyMeasurable]

private lemma q1_T_tan_ccInf_schwartz_lift {n : ℕ} (r δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : r ≤ (2 * m : ℝ))
    {χtd : C87.ChartSpace n → ℝ} (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    {g : C87.ChartSpace n → ℂ} (hg_cd : ContDiff ℝ ∞ g) (_hg_cs : HasCompactSupport g) :
    ∃ G : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ y : C87.ChartSpace n, y.2 < 0 → G y = T_tan r δ m χtd g y) ∧
      (∀ y : C87.ChartSpace n, y ∉ tsupport χtd → G y = 0) := by
  let f : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * g w
  have hf_cd : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.comp hχtd_cd).mul hg_cd
  have hf_cs : HasCompactSupport f := (hχtd_cs.comp_left Complex.ofReal_zero).mul_right
  let F₀ := TangentialMultiplier.ccInfToSchwartz hf_cd hf_cs
  let sym := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) r δ m
  let M := TangentialMultiplier.tangentialMultCLM sym F₀
  refine ⟨fun y => (χtd y : ℂ) * M y,
    (Complex.ofRealCLM.contDiff.comp hχtd_cd).mul (M.smooth ⊤),
    (hχtd_cs.comp_left Complex.ofReal_zero).mul_right,
    fun y hy => ?_, fun y hy => ?_⟩
  · have hsp := (tanBesselL2_slice_props (sliceCCInf_of_contDiff_hasCompactSupport hf_cd hf_cs)
        hδ m hm y.2 hy).2.2.1 y.1
    simp only [Prod.mk.eta] at hsp
    have hslice : (fun z' => f (z', y.2)) = fun z' => F₀ (z', y.2) := funext fun _ => rfl
    have hM : M y = TangentialBesselOp.tanBesselL2 r δ m f y := by
      rw [hsp, hslice, ← tangentialMultFn_eq_fourierInvHat sym F₀ y,
        ← TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn
          (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol r hδ.le m) F₀ y]
    change (χtd y : ℂ) * M y = T_tan r δ m χtd g y
    rw [hM]; rfl
  · simp [image_eq_zero_of_notMem_tsupport hy]

private lemma q1_tildeCoeff_compact_schwartz_lift {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {K : Set (Cn n)} (hK_comp : IsCompact K) (hK_sub : K ⊆ U)
    {u : PQForm n p q} (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    (hu_van : ∀ z : Cn n, z ∉ K → u z = 0)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    ∃ G : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧
      (∀ y : C87.ChartSpace n, y.2 ≤ 0 → G y = C83.W9.tildeCoeff sys u I J y) := by
  classical
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' K
  have hKy_comp : IsCompact Ky :=
    hK_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hK_sub.trans hU_sub))
  have hKy_sub : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono (hK_sub.trans hU_sub)
  obtain ⟨η, hη_cd, hη_cs, hη_sub, _, hη_eq⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image hKy_sub
  obtain ⟨G, hG_cd, hG_cs, hG_eq⟩ :=
    tildeCoeff_mul_cutoff_schwartz sys sys.isOpen_Uc Set.Subset.rfl hu_sm hη_cd hη_cs hη_sub I J
  refine ⟨G, hG_cd, hG_cs, fun y hy => ?_⟩
  rw [← hG_eq ⟨trivial, hy⟩]
  dsimp only
  by_cases hyKy : y ∈ Ky
  · rw [hη_eq y hyKy, Complex.ofReal_one, one_mul]
  · have htc0 : C83.W9.tildeCoeff sys u I J y = 0 := by
      dsimp only [C83.W9.tildeCoeff]
      split_ifs with hyUc
      · have hznotK : sys.Ψinv y ∉ K := fun hm => hyKy ⟨sys.Ψinv y, hm, sys.right_inv hyUc.1⟩
        exact coeffIJ_zero_at sys u I J (hu_van (sys.Ψinv y) hznotK)
      · rfl
    rw [htc0, mul_zero]

private lemma eq_on_inter_closure_of_eqOn_open {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) {f g : E → F}
    (hf : C83.W9.CkInterClosureW9 0 I Set.univ f)
    (hg : C83.W9.CkInterClosureW9 0 I Set.univ g)
    (heq : ∀ z ∈ O ∩ I, f z = g z) :
    ∀ z ∈ closure O ∩ I, f z = g z := by
  intro z hz
  have hz_cl : z ∈ closure (O ∩ I) := by
    rw [Set.inter_comm]
    exact hI.inter_closure ⟨hz.2, hz.1⟩
  have _hnb : (𝓝[O ∩ I] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
  have hf_cont : ContinuousOn f (closure I) := hf.2.1.mono fun _ hx => ⟨trivial, hx⟩
  have hg_cont : ContinuousOn g (closure I) := hg.2.1.mono fun _ hx => ⟨trivial, hx⟩
  have h1 := (hf_cont z (subset_closure hz.2)).tendsto.mono_left
    (nhdsWithin_mono z ((Set.inter_subset_right (s := O) (t := I)).trans subset_closure))
  have h2 := (hg_cont z (subset_closure hz.2)).tendsto.mono_left
    (nhdsWithin_mono z ((Set.inter_subset_right (s := O) (t := I)).trans subset_closure))
  have hev : Filter.EventuallyEq (𝓝[O ∩ I] z) f g :=
    eventually_nhdsWithin_of_forall heq
  exact tendsto_nhds_unique h1 (h2.congr' hev.symm)

private lemma q1_dbar_vartheta_eqOn_of_eqOn_open {n p q : ℕ} (S : C83.W9.Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) {u₁ u₂ : PQForm n p q}
    (heq : ∀ z ∈ O, u₁ z = u₂ z) :
    ∀ z ∈ O ∩ S.Ω, S.dbar u₁ z = S.dbar u₂ z ∧ S.vartheta u₁ z = S.vartheta u₂ z := by
  intro z hz
  have hz_nhds : O ∩ S.Ω ∈ 𝓝 z := (hO.inter S.isOpen_Ω).mem_nhds hz
  have hdbar : S.dbar u₁ z = S.dbar u₂ z := by
    apply FormFiber.ext
    intro I J
    change PQForm.coeff (S.dbar u₁) I J z = PQForm.coeff (S.dbar u₂) I J z
    simp only [C83.W9.Setting.dbar, PQForm.coeff, PQForm.ofCoeff]
    refine congrArg (koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
    refine congrArg (wedgeSign J.1 k.1 * ·) ?_
    have hceq : PQForm.coeff u₁ I (J.erase k.1 k.2) =ᶠ[𝓝 z] PQForm.coeff u₂ I (J.erase k.1 k.2) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ S.Ω, hz_nhds, fun w hw => by
        simp [PQForm.coeff, heq w hw.1]⟩
    have hfd : C83.W9.fderivLim S.Ω (PQForm.coeff u₁ I (J.erase k.1 k.2)) z =
        C83.W9.fderivLim S.Ω (PQForm.coeff u₂ I (J.erase k.1 k.2)) z := by
      rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz.2,
        C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz.2, hceq.fderiv_eq]
    rw [C83.W9.dzbarLim, C83.W9.dzbarLim, hfd]
  have hvartheta : S.vartheta u₁ z = S.vartheta u₂ z := by
    dsimp only [C83.W9.Setting.vartheta]
    refine congrArg (fun f => ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) f) ?_
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff]
    refine congrArg (-koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
    let tH₁ : PQForm n p q := fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u₁ w)
    let tH₂ : PQForm n p q := fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u₂ w)
    have hpeq : PQForm.prependBar tH₁ I k K =ᶠ[𝓝 z] PQForm.prependBar tH₂ I k K :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ S.Ω, hz_nhds, fun w hw => by
        simp [PQForm.prependBar, tH₁, tH₂, heq w hw.1]⟩
    have hfd : C83.W9.fderivLim S.Ω (PQForm.prependBar tH₁ I k K) z =
        C83.W9.fderivLim S.Ω (PQForm.prependBar tH₂ I k K) z := by
      rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz.2,
        C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz.2, hpeq.fderiv_eq]
    change C83.W9.dzLim S.Ω k (PQForm.prependBar tH₁ I k K) z =
      C83.W9.dzLim S.Ω k (PQForm.prependBar tH₂ I k K) z
    rw [C83.W9.dzLim, C83.W9.dzLim, hfd]
  exact ⟨hdbar, hvartheta⟩

private lemma q1_dbar_vartheta_zero_of_eqOn_open {n p q : ℕ} (S : C83.W9.Setting n)
    {O : Set (Cn n)} (hO : IsOpen O) {u : PQForm n p q}
    (hzero : ∀ z ∈ O, u z = 0) :
    ∀ z ∈ O ∩ S.Ω, S.dbar u z = 0 ∧ S.vartheta u z = 0 := by
  intro z hz
  have heq := q1_dbar_vartheta_eqOn_of_eqOn_open S hO hzero z hz
  have hfd0 : ∀ (f : Cn n → ℂ), (∀ w, f w = 0) → C83.W9.fderivLim S.Ω f z = 0 := fun f hf => by
    have hfeq : f = fun _ => (0 : ℂ) := funext hf
    rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hz.2, hfeq]
    exact fderiv_const_apply (0 : ℂ)
  have hd0 : S.dbar (0 : PQForm n p q) z = 0 := congrFun S.dbar_zero z
  have hv0 : S.vartheta (0 : PQForm n p q) z = 0 := by
    dsimp only [C83.W9.Setting.vartheta]
    have hinner0 : (FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n,
          C83.W9.dzLim S.Ω k (PQForm.prependBar (fun w => (S.kappa w : ℂ) •
            C83.W9.metricSharp (S.G w) ((0 : PQForm n p q) w)) I k K) z : FormFiber n p (q - 1)) = 0 := by
      apply FormFiber.ext
      intro I K
      rw [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
      have hsum0 : ∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar (fun w => (S.kappa w : ℂ) •
          C83.W9.metricSharp (S.G w) ((0 : PQForm n p q) w)) I k K) z = 0 := by
        refine Finset.sum_eq_zero fun k _ => ?_
        have hfd := hfd0 (PQForm.prependBar (fun w => (S.kappa w : ℂ) •
            C83.W9.metricSharp (S.G w) ((0 : PQForm n p q) w)) I k K) fun w => by
          have htH0 : (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) ((0 : PQForm n p q) w)) w = 0 := by
            simp only [Pi.zero_apply, C83.W9.metricSharp_zero, smul_zero]
          change FormFiber.prependBar _ I k K = 0
          rw [htH0]
          exact q1_formFiber_prependBar_zero I k K
        rw [C83.W9.dzLim, hfd]
        simp only [zero_apply, mul_zero, sub_self]
      rw [hsum0, mul_zero]
    rw [hinner0, C83.W9.metricFlat_zero, smul_zero]
  exact ⟨heq.1.trans hd0, heq.2.trans hv0⟩

private lemma q1_dbar_vartheta_cut_eqOn_tsupport {n p q : ℕ} (S : C83.W9.Setting n)
    {χ χ₁ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {W : PQForm n p q} (hW_sm : C83.W9.SmoothOnClosureW9 S.Ω W)
    (hW₁_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • W z)) :
    ∀ z ∈ tsupport χ ∩ S.Ω,
      S.dbar (fun z => (χ₁ z : ℂ) • W z) z = S.dbar W z ∧
        S.vartheta (fun z => (χ₁ z : ℂ) • W z) z = S.vartheta W z := by
  intro z hz
  let W₁ : PQForm n p q := fun z => (χ₁ z : ℂ) • W z
  have hsupp_open : IsOpen (Function.support χ) :=
    isOpen_iff_mem_nhds.mpr fun w hw => hχ_cd.continuous.continuousAt.eventually_ne hw
  have hopen_eq : ∀ w ∈ Function.support χ ∩ S.Ω,
      S.dbar W₁ w = S.dbar W w ∧ S.vartheta W₁ w = S.vartheta W w :=
    q1_dbar_vartheta_eqOn_of_eqOn_open S hsupp_open fun w hw => by
      simp [W₁, hχ_eq w (subset_tsupport χ hw)]
  have hd_eq : S.dbar W₁ z = S.dbar W z :=
    eq_on_inter_closure_of_eqOn_open S.isOpen_Ω
      (smoothOnClosureW9_dbar S hW₁_sm 0) (smoothOnClosureW9_dbar S hW_sm 0)
      (fun w hw => (hopen_eq w hw).1) z hz
  have hv_eq : S.vartheta W₁ z = S.vartheta W z :=
    eq_on_inter_closure_of_eqOn_open S.isOpen_Ω
      (smoothOnClosureW9_vartheta S hW₁_sm 0) (smoothOnClosureW9_vartheta S hW_sm 0)
      (fun w hw => (hopen_eq w hw).2) z hz
  exact ⟨hd_eq, hv_eq⟩

private lemma q1Diag_eq_q1_re_of_domQ {n p q : ℕ} (S : C83.W9.Setting n)
    (hq1 : 1 ≤ q) {u : PQForm n p q} (hu_dom : u ∈ C83.W9.DomQ S p q) :
    S.Q1Diag u = (S.Q1 u u).re := by
  have hu_wd := C83.W9.Setting.weakDbar_spec hu_dom.1
  have hu_ds := C83.W9.Setting.dbarStar_spec hu_dom.2
  have hu_mem : C83.W9.MemL2Form S u := hu_wd.1
  have hwd_mem : C83.W9.MemL2Form S (S.weakDbar u) := hu_wd.2.1
  have hds_mem : C83.W9.MemL2Form S (S.dbarStar u) := by
    have h := hu_ds.2.2
    simp only [hq1, ↓reduceIte] at h
    exact h.1
  have hl2_re : ∀ {r : ℕ} (v : PQForm n p r), C83.W9.MemL2Form S v →
      S.l2NormSq v = (S.l2Inner v v).re := fun {r} v hv => by
    have hInt := W9KohnNirenberg.integrableOn_fiberInner_of_memL2Form hv hv
    unfold C83.W9.Setting.l2NormSq C83.W9.Setting.l2Inner C83.W9.Setting.fiberNormSq C83.W9.Setting.fiberInner
    exact Complex.reCLM.integral_comp_comm hInt
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag C83.W9.Setting.Q1 C83.W9.Setting.Q
  rw [Complex.add_re, Complex.add_re,
    hl2_re (S.weakDbar u) hwd_mem, hl2_re (S.dbarStar u) hds_mem, hl2_re u hu_mem]

private lemma q1_eq_classical_of_domQ {n p q : ℕ} (S : C83.W9.Setting n)
    {u v : PQForm n p q}
    (hu_wd : C83.W9.IsWeakDbar S u (S.dbar u)) (hu_ds : C83.W9.IsDbarStar S u (S.vartheta u))
    (hv_wd : C83.W9.IsWeakDbar S v (S.dbar v)) (hv_ds : C83.W9.IsDbarStar S v (S.vartheta v))
    (hu_dom : u ∈ C83.W9.DomQ S p q) (hv_dom : v ∈ C83.W9.DomQ S p q) :
    S.Q1 u v = S.l2Inner (S.dbar u) (S.dbar v) + S.l2Inner (S.vartheta u) (S.vartheta v) + S.l2Inner u v := by
  have hwd_u := W9KohnNirenberg.isWeakDbar_unique_ae (C83.W9.Setting.weakDbar_spec hu_dom.1) hu_wd
  have hwd_v := W9KohnNirenberg.isWeakDbar_unique_ae (C83.W9.Setting.weakDbar_spec hv_dom.1) hv_wd
  have hds_u := W9KohnNirenberg.isDbarStar_unique_ae (C83.W9.Setting.dbarStar_spec hu_dom.2) hu_ds
  have hds_v := W9KohnNirenberg.isDbarStar_unique_ae (C83.W9.Setting.dbarStar_spec hv_dom.2) hv_ds
  have h1 : S.l2Inner (S.weakDbar u) (S.weakDbar v) = S.l2Inner (S.dbar u) (S.dbar v) :=
    (W9KohnNirenberg.l2Inner_congr_left hwd_u).trans (W9KohnNirenberg.l2Inner_congr_right hwd_v)
  have h2 : S.l2Inner (S.dbarStar u) (S.dbarStar v) = S.l2Inner (S.vartheta u) (S.vartheta v) :=
    (W9KohnNirenberg.l2Inner_congr_left hds_u).trans (W9KohnNirenberg.l2Inner_congr_right hds_v)
  dsimp only [C83.W9.Setting.Q1, C83.W9.Setting.Q]
  exact congrArg (· + S.l2Inner u v) (congrArg₂ (· + ·) h1 h2)

private lemma q1_eq_of_cut {n p q : ℕ} (S : C83.W9.Setting n)
    {χ χ₁ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {W Φ_star : PQForm n p q}
    (hW_sm : C83.W9.SmoothOnClosureW9 S.Ω W)
    (hW₁_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • W z))
    (hW_wd : C83.W9.IsWeakDbar S W (S.dbar W))
    (hW_ds : C83.W9.IsDbarStar S W (S.vartheta W))
    (hW₁_wd : C83.W9.IsWeakDbar S (fun z => (χ₁ z : ℂ) • W z) (S.dbar (fun z => (χ₁ z : ℂ) • W z)))
    (hW₁_ds : C83.W9.IsDbarStar S (fun z => (χ₁ z : ℂ) • W z) (S.vartheta (fun z => (χ₁ z : ℂ) • W z)))
    (hΦs_wd : C83.W9.IsWeakDbar S Φ_star (S.dbar Φ_star))
    (hΦs_ds : C83.W9.IsDbarStar S Φ_star (S.vartheta Φ_star))
    (hW_dom : W ∈ C83.W9.DomQ S p q)
    (hW₁_dom : (fun z => (χ₁ z : ℂ) • W z) ∈ C83.W9.DomQ S p q)
    (hΦs_dom : Φ_star ∈ C83.W9.DomQ S p q)
    (hΦs_van : ∀ z : Cn n, z ∉ tsupport χ → Φ_star z = 0) :
    S.Q1 W Φ_star = S.Q1 (fun z => (χ₁ z : ℂ) • W z) Φ_star := by
  have hts_eq := q1_dbar_vartheta_cut_eqOn_tsupport S hχ_cd hχ_eq hW_sm hW₁_sm
  have hΦs_out : ∀ z ∈ (tsupport χ)ᶜ ∩ S.Ω,
      S.dbar Φ_star z = 0 ∧ S.vartheta Φ_star z = 0 :=
    q1_dbar_vartheta_zero_of_eqOn_open S (isClosed_tsupport χ).isOpen_compl hΦs_van
  have hL := q1_eq_classical_of_domQ S hW_wd hW_ds hΦs_wd hΦs_ds hW_dom hΦs_dom
  have hR := q1_eq_classical_of_domQ S hW₁_wd hW₁_ds hΦs_wd hΦs_ds hW₁_dom hΦs_dom
  have hl1 : S.l2Inner (S.dbar W) (S.dbar Φ_star) =
      S.l2Inner (S.dbar (fun z => (χ₁ z : ℂ) • W z)) (S.dbar Φ_star) := by
    dsimp only [C83.W9.Setting.l2Inner]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzts : z ∈ tsupport χ
    · exact congrArg (fun a => S.fiberInner z a (S.dbar Φ_star z)) (hts_eq z ⟨hzts, hz⟩).1.symm
    · have h0 := (hΦs_out z ⟨hzts, hz⟩).1
      have hfz : ∀ v : FormFiber n p (q + 1), S.fiberInner z v (S.dbar Φ_star z) = 0 := fun v =>
        (congrArg (fun b => C87.fiberMetricInner (S.G z) v b) h0).trans (C87.fiberMetricInner_zero_right (S.G z) v)
      exact (hfz _).trans (hfz _).symm
  have hl2 : S.l2Inner (S.vartheta W) (S.vartheta Φ_star) =
      S.l2Inner (S.vartheta (fun z => (χ₁ z : ℂ) • W z)) (S.vartheta Φ_star) := by
    dsimp only [C83.W9.Setting.l2Inner]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzts : z ∈ tsupport χ
    · exact congrArg (fun a => S.fiberInner z a (S.vartheta Φ_star z)) (hts_eq z ⟨hzts, hz⟩).2.symm
    · have h0 := (hΦs_out z ⟨hzts, hz⟩).2
      have hfz : ∀ v : FormFiber n p (q - 1), S.fiberInner z v (S.vartheta Φ_star z) = 0 := fun v =>
        (congrArg (fun b => C87.fiberMetricInner (S.G z) v b) h0).trans (C87.fiberMetricInner_zero_right (S.G z) v)
      exact (hfz _).trans (hfz _).symm
  have hl3 : S.l2Inner W Φ_star = S.l2Inner (fun z => (χ₁ z : ℂ) • W z) Φ_star := by
    dsimp only [C83.W9.Setting.l2Inner]
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    by_cases hzts : z ∈ tsupport χ
    · refine congrArg (fun a => S.fiberInner z a (Φ_star z)) ?_
      rw [hχ_eq z hzts, Complex.ofReal_one, one_smul]
    · have h0 := hΦs_van z hzts
      have hfz : ∀ v : FormFiber n p q, S.fiberInner z v (Φ_star z) = 0 := fun v =>
        (congrArg (fun b => C87.fiberMetricInner (S.G z) v b) h0).trans (C87.fiberMetricInner_zero_right (S.G z) v)
      exact (hfz _).trans (hfz _).symm
  exact hL.trans ((congrArg₂ (· + ·) (congrArg₂ (· + ·) hl1 hl2) hl3).trans hR.symm)

private lemma evalFirstOrderOp_contDiff_hasCompactSupport {n : ℕ} {Iout Iin : Type} [Fintype Iin]
    (hn : 1 ≤ n) (atd : C87.ChartSpace n → ℂ) (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    (S_mat : Matrix Iout Iin ℂ)
    (DTantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout Iin ℂ)
    (DZerotd : C87.ChartSpace n → Matrix Iout Iin ℂ)
    (hDT_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => DTantd i y a b))
    (hDT_cs : ∀ i a b, HasCompactSupport (fun y => DTantd i y a b))
    (hDZ_cd : ∀ a b, ContDiff ℝ ∞ (fun y => DZerotd y a b))
    (hDZ_cs : ∀ a b, HasCompactSupport (fun y => DZerotd y a b))
    (G : Iin → C87.ChartSpace n → ℂ) (hG : ∀ b, ContDiff ℝ ∞ (G b) ∧ HasCompactSupport (G b))
    (a : Iout) :
    ContDiff ℝ ∞ (evalFirstOrderOp hn atd S_mat DTantd DZerotd G a) ∧
      HasCompactSupport (evalFirstOrderOp hn atd S_mat DTantd DZerotd G a) := by
  have h_eq : evalFirstOrderOp hn atd S_mat DTantd DZerotd G a = fun w =>
      atd w * (∑ b : Iin, S_mat a b * BoundaryCoords.chartNormDeriv hn (G b) w) +
      (∑ i : Fin (2 * n - 1), ∑ b : Iin, DTantd i w a b * BoundaryCoords.chartTanDeriv i (G b) w) +
      (∑ b : Iin, DZerotd w a b * G b w) := funext fun w => by
    simp [evalFirstOrderOp, Matrix.mulVec, dotProduct]
  rw [h_eq]
  constructor
  · unfold BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv C87.partialChart
    exact ((hatd_cd.mul (ContDiff.sum fun b _ => contDiff_const.mul
        (((hG b).1.fderiv_right (by simp)).clm_apply contDiff_const))).add
      (ContDiff.sum fun i _ => ContDiff.sum fun b _ => (hDT_cd i a b).mul
        (((hG b).1.fderiv_right (by simp)).clm_apply contDiff_const))).add
      (ContDiff.sum fun b _ => (hDZ_cd a b).mul (hG b).1)
  · have h_tan : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n - 1))), HasCompactSupport (fun w =>
        ∑ b : Iin, DTantd i w a b * BoundaryCoords.chartTanDeriv i (G b) w) := fun i _ =>
      hasCompactSupport_sum (f := fun b w => DTantd i w a b * BoundaryCoords.chartTanDeriv i (G b) w)
        fun b _ => (hDT_cs i a b).mul_right
    have h_zero : HasCompactSupport (fun w => ∑ b : Iin, DZerotd w a b * G b w) :=
      hasCompactSupport_sum (f := fun b w => DZerotd w a b * G b w) fun b _ => (hDZ_cs a b).mul_right
    exact (hatd_cs.mul_right.add (hasCompactSupport_sum h_tan)).add h_zero

private lemma q1_comm_deg_piece {n p q : ℕ} {Ideg : Type} [Fintype Ideg]
    (S : C83.W9.Setting n) (r_prev r : ℝ) (m : ℕ)
    (hm : r ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (τA τB : ℝ) (hτA : 0 < τA)
    (χtd κtd_fn κtd_inv : C87.ChartSpace n → ℝ)
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (κ_max : ℝ) (hκ_max0 : 0 ≤ κ_max) (hκ_bdd : ∀ y, |κtd_fn y| ≤ κ_max)
    (hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)))
    (hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)))
    (atd : C87.ChartSpace n → ℂ)
    (S_deg : Matrix Ideg (FormIdx n p q) ℂ)
    (DTan_deg : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DZero_deg : C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (G_W G_Φ T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ)
    (FTot : Ideg → C87.ChartSpace n → ℂ)
    (hFTot : ∀ a, SliceCCInfOnHalfSpace (FTot a) ∧ MemLp (FTot a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hDΦ_cd : ∀ a, ContDiff ℝ ∞ (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a))
    (hDΦ_cs : ∀ a, HasCompactSupport (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a))
    (hDW_cd : ∀ a, ContDiff ℝ ∞ (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_W a))
    (hDW_cs : ∀ a, HasCompactSupport (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_W a))
    (hDΦs_mem : ∀ a, MemLp (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hFT_eq_DW : ∀ a w, w.2 < 0 →
      (χtd w : ℂ) * FTot a w = (χtd w : ℂ) * evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_W a w)
    (E_l2 D12_norm R_adj C_dir C_low : ℝ)
    (h_l2 : ∀ a : Ideg, normSqH (fun y =>
        evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a y -
        T_tan r δ m χtd (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_W a) y) ≤ E_l2)
    (h_adj : ∀ a : Ideg, |(∫ y in C83.W9.HalfSpaceOpen n, FTot a y * starRingEnd ℂ
        ((κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg
            (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y -
          T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
            evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a w) y) ∂volume).re| ≤
      τB * D12_norm + ((4 * τB)⁻¹ * C_dir + C_low) * (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (FTot a)) + R_adj)) :
    ∑ a : Ideg, (∫ y in C83.W9.HalfSpaceOpen n,
        (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a y *
          starRingEnd ℂ (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a y)) *
          (κtd_fn y : ℂ) ∂volume).re ≤
      ∑ a : Ideg, (∫ y in C83.W9.HalfSpaceOpen n,
          (FTot a y * starRingEnd ℂ (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg
            (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a y)) *
            (κtd_fn y : ℂ) ∂volume).re +
        (τA * ∑ a : Ideg, normSqH (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a) +
          (Fintype.card Ideg : ℝ) * τB * D12_norm +
          ((4 * τA)⁻¹ * κ_max ^ 2 * (Fintype.card Ideg : ℝ) * E_l2 +
            ((4 * τB)⁻¹ * C_dir + C_low) *
              (∑ a : Ideg, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (FTot a)) +
                (Fintype.card Ideg : ℝ) * R_adj))) := by
  let DΦ := fun a => evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a
  let DW := fun a => evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_W a
  let DΦs := fun a => evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hterm : ∀ a : Ideg,
      (∫ y in C83.W9.HalfSpaceOpen n, (DΦ a y * starRingEnd ℂ (DΦ a y)) * (κtd_fn y : ℂ) ∂volume).re ≤
        (∫ y in C83.W9.HalfSpaceOpen n, (FTot a y * starRingEnd ℂ (DΦs a y)) * (κtd_fn y : ℂ) ∂volume).re +
        (τA * normSqH (DΦ a) + τB * D12_norm +
          ((4 * τA)⁻¹ * κ_max ^ 2 * E_l2 +
            ((4 * τB)⁻¹ * C_dir + C_low) *
              (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (FTot a)) + R_adj))) := by
    intro a
    have hDΦ_mem : MemLp (DΦ a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hDΦ_cd a).continuous.memLp_of_hasCompactSupport (hDΦ_cs a) : MemLp _ 2 volume).restrict _
    have hDW_mem : MemLp (DW a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hDW_cd a).continuous.memLp_of_hasCompactSupport (hDW_cs a) : MemLp _ 2 volume).restrict _
    have hκDΦ_mem : MemLp (fun y => (κtd_fn y : ℂ) * DΦ a y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hκC_cd hκC_cs hDΦ_mem
    have hT_DW_mem : MemLp (T_tan r δ m χtd (DW a)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs hDW_mem
    have hT_FT_mem : MemLp (T_tan r δ m χtd (FTot a)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs (hFTot a).2
    have hT_κDΦ_mem : MemLp (T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * DΦ a w)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_T_tan r δ m hm hδ hχtd_cd hχtd_cs hκDΦ_mem
    have hκDΦs_mem : MemLp (fun y => (κtd_fn y : ℂ) * DΦs a y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hκC_cd hκC_cs (hDΦs_mem a)
    have hdiff_mem : MemLp (fun y => DΦ a y - T_tan r δ m χtd (DW a) y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      hDΦ_mem.sub hT_DW_mem
    have hκdiff_mem : MemLp (fun y => (κtd_fn y : ℂ) * (DΦ a y - T_tan r δ m χtd (DW a) y)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hκC_cd hκC_cs hdiff_mem
    have hT_eq_H : ∀ y ∈ C83.W9.HalfSpaceOpen n, T_tan r δ m χtd (FTot a) y = T_tan r δ m χtd (DW a) y :=
      fun y hy => by
        dsimp only [T_tan]
        have hDW_sl : SliceCCInfOnHalfSpace (fun w => (χtd w : ℂ) * DW a w) :=
          sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hDW_cd a)) hχC_cs.mul_right
        rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm hDW_sl (hFT_eq_DW a) hy]
    have hsplit1 :
        (∫ y in C83.W9.HalfSpaceOpen n, (DΦ a y * starRingEnd ℂ (DΦ a y)) * (κtd_fn y : ℂ) ∂volume) =
        (∫ y in C83.W9.HalfSpaceOpen n, T_tan r δ m χtd (FTot a) y * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y) ∂volume) +
          (∫ y in C83.W9.HalfSpaceOpen n, (DΦ a y - T_tan r δ m χtd (DW a) y) * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y) ∂volume) := by
      have hi1 : IntegrableOn (fun y => T_tan r δ m χtd (FTot a) y * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y))
          (C83.W9.HalfSpaceOpen n) volume :=
        hT_FT_mem.integrable_mul (hκDΦ_mem.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp only [Pi.star_apply, Complex.star_def]))
      have hi2 : IntegrableOn (fun y => (DΦ a y - T_tan r δ m χtd (DW a) y) * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y))
          (C83.W9.HalfSpaceOpen n) volume :=
        hdiff_mem.integrable_mul (hκDΦ_mem.star.ae_eq (Filter.Eventually.of_forall fun _ => by simp only [Pi.star_apply, Complex.star_def]))
      rw [← integral_add hi1 hi2]
      refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
      rw [hT_eq_H y hy, map_mul, Complex.conj_ofReal]; ring
    have hsym :
        (∫ y in C83.W9.HalfSpaceOpen n, T_tan r δ m χtd (FTot a) y * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y) ∂volume) =
        (∫ y in C83.W9.HalfSpaceOpen n, FTot a y * starRingEnd ℂ (T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * DΦ a w) y) ∂volume) := by
      have h1_mem : MemLp (fun w => (χtd w : ℂ) * FTot a w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
        memLp_mul_bounded hχC_cd hχC_cs (hFTot a).2
      have h2_mem : MemLp (fun w => (χtd w : ℂ) * ((κtd_fn w : ℂ) * DΦ a w)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
        memLp_mul_bounded hχC_cd hχC_cs hκDΦ_mem
      have hsym0 := TangentialBesselOp.tanBesselL2_symm_halfSpace r m hm hδ h1_mem h2_mem
      have heqL : (∫ y in C83.W9.HalfSpaceOpen n, T_tan r δ m χtd (FTot a) y * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y) ∂volume) =
          ∫ y in C83.W9.HalfSpaceOpen n,
            TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * FTot a w) y *
              starRingEnd ℂ ((fun w => (χtd w : ℂ) * ((κtd_fn w : ℂ) * DΦ a w)) y) ∂volume := by
        refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y _ => ?_
        dsimp only [T_tan]; simp only [map_mul, Complex.conj_ofReal]; ring
      have heqR : (∫ y in C83.W9.HalfSpaceOpen n, FTot a y *
            starRingEnd ℂ (T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * DΦ a w) y) ∂volume) =
          ∫ y in C83.W9.HalfSpaceOpen n,
            ((χtd y : ℂ) * FTot a y) *
              starRingEnd ℂ (TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * ((κtd_fn w : ℂ) * DΦ a w)) y) ∂volume := by
        refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y _ => ?_
        dsimp only [T_tan]; simp only [map_mul, Complex.conj_ofReal]; ring
      rw [heqL, heqR, hsym0]
    have hsplit2 :
        (∫ y in C83.W9.HalfSpaceOpen n, FTot a y * starRingEnd ℂ (T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * DΦ a w) y) ∂volume) =
        (∫ y in C83.W9.HalfSpaceOpen n, (FTot a y * starRingEnd ℂ (DΦs a y)) * (κtd_fn y : ℂ) ∂volume) -
          (∫ y in C83.W9.HalfSpaceOpen n, FTot a y * starRingEnd ℂ
            ((κtd_fn y : ℂ) * DΦs a y - T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * DΦ a w) y) ∂volume) := by
      have hi1 : IntegrableOn (fun y => (FTot a y * starRingEnd ℂ (DΦs a y)) * (κtd_fn y : ℂ))
          (C83.W9.HalfSpaceOpen n) volume :=
        integrableOn_mul_conj_realWeight hκC_cd hκC_cs (hFTot a).2 (hDΦs_mem a)
      have hi2 : IntegrableOn (fun y => FTot a y * starRingEnd ℂ
            ((κtd_fn y : ℂ) * DΦs a y - T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * DΦ a w) y))
          (C83.W9.HalfSpaceOpen n) volume :=
        (hFTot a).2.integrable_mul ((hκDΦs_mem.sub hT_κDΦ_mem).star.ae_eq (Filter.Eventually.of_forall fun _ => by
          simp only [Pi.star_apply, Pi.sub_apply, Complex.star_def]))
      rw [← integral_sub hi1 hi2]
      refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y _ => ?_
      simp only [map_sub, map_mul, Complex.conj_ofReal]; ring
    have hb_l2 : (∫ y in C83.W9.HalfSpaceOpen n,
          (DΦ a y - T_tan r δ m χtd (DW a) y) * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y) ∂volume).re ≤
        τA * normSqH (DΦ a) + (4 * τA)⁻¹ * κ_max ^ 2 * E_l2 := by
      have hconj : (∫ y in C83.W9.HalfSpaceOpen n,
            (DΦ a y - T_tan r δ m χtd (DW a) y) * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y) ∂volume).re =
          (∫ y in C83.W9.HalfSpaceOpen n,
            DΦ a y * starRingEnd ℂ ((κtd_fn y : ℂ) * (DΦ a y - T_tan r δ m χtd (DW a) y)) ∂volume).re := by
        have hcr : (∫ y in C83.W9.HalfSpaceOpen n,
              (DΦ a y - T_tan r δ m χtd (DW a) y) * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y) ∂volume).re =
            (starRingEnd ℂ (∫ y in C83.W9.HalfSpaceOpen n,
              (DΦ a y - T_tan r δ m χtd (DW a) y) * starRingEnd ℂ ((κtd_fn y : ℂ) * DΦ a y) ∂volume)).re :=
          (Complex.conj_re _).symm
        rw [hcr, ← integral_conj]
        congr 1
        refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y _ => ?_
        simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      have htau := abs_re_integral_mul_conj_le_tau hDΦ_mem hκdiff_mem hτA
      have hκ_le : normSqH (fun y => (κtd_fn y : ℂ) * (DΦ a y - T_tan r δ m χtd (DW a) y)) ≤
          κ_max ^ 2 * E_l2 :=
        (normSqH_bdd_mul_le hκ_max0 (fun y => by simpa [Real.norm_eq_abs] using hκ_bdd y) hdiff_mem).trans
          (mul_le_mul_of_nonneg_left (h_l2 a) (sq_nonneg κ_max))
      have hmul : (4 * τA)⁻¹ * normSqH (fun y => (κtd_fn y : ℂ) * (DΦ a y - T_tan r δ m χtd (DW a) y)) ≤
          (4 * τA)⁻¹ * κ_max ^ 2 * E_l2 := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hκ_le (inv_nonneg.mpr (mul_nonneg (by norm_num) hτA.le))
      rw [hconj]
      exact (le_abs_self _).trans (htau.trans (add_le_add le_rfl hmul))
    have hb_adj : -(∫ y in C83.W9.HalfSpaceOpen n, FTot a y * starRingEnd ℂ
            ((κtd_fn y : ℂ) * DΦs a y - T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * DΦ a w) y) ∂volume).re ≤
        τB * D12_norm + ((4 * τB)⁻¹ * C_dir + C_low) *
          (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (FTot a)) + R_adj) :=
      (neg_le_abs _).trans (h_adj a)
    rw [hsplit1, Complex.add_re, hsym, hsplit2, Complex.sub_re]
    have h_alg : ∀ x0 x1 x2 b1 b2 : ℝ, x1 ≤ b1 → -x2 ≤ b2 → (x0 - x2) + x1 ≤ x0 + (b1 + b2) :=
      fun _ _ _ _ _ h1 h2 => by linarith
    exact (h_alg _ _ _ _ _ hb_l2 hb_adj).trans (le_of_eq (by ring))
  calc ∑ a : Ideg, (∫ y in C83.W9.HalfSpaceOpen n, (DΦ a y * starRingEnd ℂ (DΦ a y)) * (κtd_fn y : ℂ) ∂volume).re
      ≤ ∑ a : Ideg, ((∫ y in C83.W9.HalfSpaceOpen n, (FTot a y * starRingEnd ℂ (DΦs a y)) * (κtd_fn y : ℂ) ∂volume).re +
          (τA * normSqH (DΦ a) + τB * D12_norm +
            ((4 * τA)⁻¹ * κ_max ^ 2 * E_l2 +
              ((4 * τB)⁻¹ * C_dir + C_low) *
                (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (FTot a)) + R_adj)))) :=
        Finset.sum_le_sum fun a _ => hterm a
    _ = ∑ a : Ideg, (∫ y in C83.W9.HalfSpaceOpen n, (FTot a y * starRingEnd ℂ (DΦs a y)) * (κtd_fn y : ℂ) ∂volume).re +
          (τA * ∑ a : Ideg, normSqH (DΦ a) + (Fintype.card Ideg : ℝ) * τB * D12_norm +
            ((4 * τA)⁻¹ * κ_max ^ 2 * (Fintype.card Ideg : ℝ) * E_l2 +
              ((4 * τB)⁻¹ * C_dir + C_low) *
                (∑ a : Ideg, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (FTot a)) +
                  (Fintype.card Ideg : ℝ) * R_adj))) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum]
        ring

private lemma q1_core_scalar_combine
    {κ_min κ_max N1 N2 τA τB C_l2_1 C_l2_2 Cd1 Cl1 Cd2 Cl2 : ℝ}
    {L1 L2 L0 R1 R2 R0 D1 D2 SW SD SV : ℝ}
    (hκmin0 : 0 < κ_min) (hN1 : 0 ≤ N1) (hN2 : 0 ≤ N2)
    (hCd1 : 0 ≤ Cd1) (hCl1 : 0 ≤ Cl1) (hCd2 : 0 ≤ Cd2) (hCl2 : 0 ≤ Cl2)
    (hD1 : 0 ≤ D1) (hD2 : 0 ≤ D2) (hSW : 0 ≤ SW) (hSD : 0 ≤ SD) (hSV : 0 ≤ SV)
    (hτA : τA = κ_min / 4) (hτB : τB = κ_min / (4 * (N1 + N2 + 1)))
    (hp1 : L1 ≤ R1 + (τA * D1 + N1 * τB * (D1 + D2) +
      ((4 * τA)⁻¹ * κ_max ^ 2 * N1 * (C_l2_1 * (SW + SD + SV)) +
        ((4 * τB)⁻¹ * Cd1 + Cl1) * (SD + N1 * SW))))
    (hp2 : L2 ≤ R2 + (τA * D2 + N2 * τB * (D1 + D2) +
      ((4 * τA)⁻¹ * κ_max ^ 2 * N2 * (C_l2_2 * (SW + SD + SV)) +
        ((4 * τB)⁻¹ * Cd2 + Cl2) * (SV + N2 * SW))))
    (hL_κ : κ_min * (D1 + D2) ≤ L1 + L2)
    (hL0_nn : 0 ≤ L0) (hL0_eq : L0 = R0) :
    L1 + L2 + L0 ≤ 2 * (R1 + R2 + R0) +
      2 * ((4 * τA)⁻¹ * κ_max ^ 2 * N1 * C_l2_1 +
           (4 * τA)⁻¹ * κ_max ^ 2 * N2 * C_l2_2 +
           ((4 * τB)⁻¹ * Cd1 + Cl1) * (N1 + 1) +
           ((4 * τB)⁻¹ * Cd2 + Cl2) * (N2 + 1)) * (SW + SD + SV) := by
  have hτB_pos : 0 < τB := by
    rw [hτB]
    exact div_pos hκmin0 (mul_pos (by norm_num) (by linarith))
  let D12 := D1 + D2
  let M1 := (4 * τB)⁻¹ * Cd1 + Cl1
  let M2 := (4 * τB)⁻¹ * Cd2 + Cl2
  let K1 := (4 * τA)⁻¹ * κ_max ^ 2 * N1 * C_l2_1
  let K2 := (4 * τA)⁻¹ * κ_max ^ 2 * N2 * C_l2_2
  have hD12 : 0 ≤ D12 := add_nonneg hD1 hD2
  have hM10 : 0 ≤ M1 := add_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) hτB_pos.le)) hCd1) hCl1
  have hM20 : 0 ≤ M2 := add_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg (by norm_num) hτB_pos.le)) hCd2) hCl2
  have hτ_absorb : τA * D12 + (N1 + N2) * τB * D12 ≤ (κ_min / 2) * D12 := by
    have hcoef : τA + (N1 + N2) * τB ≤ κ_min / 2 := by
      rw [hτA, hτB]
      have hdiv : (N1 + N2) * (κ_min / (4 * (N1 + N2 + 1))) ≤ κ_min / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (mul_pos (by norm_num) (by linarith)) (by norm_num)]
        nlinarith [hκmin0, hN1, hN2]
      linarith
    have hfact : τA * D12 + (N1 + N2) * τB * D12 = (τA + (N1 + N2) * τB) * D12 := by ring
    rw [hfact]
    exact mul_le_mul_of_nonneg_right hcoef hD12
  have hM1 : M1 * (SD + N1 * SW) ≤ M1 * (N1 + 1) * (SW + SD + SV) := by
    have hSD_le : SD + N1 * SW ≤ (N1 + 1) * (SW + SD + SV) := by nlinarith [hSW, hSD, hSV, hN1]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSD_le hM10
  have hM2 : M2 * (SV + N2 * SW) ≤ M2 * (N2 + 1) * (SW + SD + SV) := by
    have hSV_le : SV + N2 * SW ≤ (N2 + 1) * (SW + SD + SV) := by nlinarith [hSW, hSD, hSV, hN2]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hSV_le hM20
  have hsum12 : L1 + L2 ≤ (R1 + R2) + (κ_min / 2) * D12 +
      (K1 + K2 + M1 * (N1 + 1) + M2 * (N2 + 1)) * (SW + SD + SV) := by
    have hadd := add_le_add hp1 hp2
    have hK : (4 * τA)⁻¹ * κ_max ^ 2 * N1 * (C_l2_1 * (SW + SD + SV)) +
        (4 * τA)⁻¹ * κ_max ^ 2 * N2 * (C_l2_2 * (SW + SD + SV)) = (K1 + K2) * (SW + SD + SV) := by
      dsimp only [K1, K2]; ring
    have hR : (τA * D1 + N1 * τB * (D1 + D2)) + (τA * D2 + N2 * τB * (D1 + D2)) =
        τA * D12 + (N1 + N2) * τB * D12 := by
      dsimp only [D12]; ring
    linarith [hadd, hτ_absorb, hM1, hM2, hK, hR]
  have h12 : L1 + L2 ≤ 2 * (R1 + R2) +
      2 * (K1 + K2 + M1 * (N1 + 1) + M2 * (N2 + 1)) * (SW + SD + SV) := by
    have hsub : (κ_min / 2) * D12 ≤ (1 / 2 : ℝ) * (L1 + L2) := by
      change (κ_min / 2) * (D1 + D2) ≤ (1 / 2 : ℝ) * (L1 + L2)
      linarith [hL_κ]
    linarith [hsum12, hsub]
  linarith [h12, hL0_nn, hL0_eq]

private lemma q1_commutator_chart_core {n p q : ℕ} (S : C83.W9.Setting n)
    (r_prev r ε : ℝ) (m : ℕ) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (_hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (_hε0 : 0 < ε) (_hε1 : ε ≤ 1)
    {δ : ℝ} (hδ : 0 < δ)
    (χtd κtd_fn κtd_inv : C87.ChartSpace n → ℝ)
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)))
    (hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)))
    (hκ_nn : ∀ y, 0 ≤ κtd_fn y)
    (κ_min κ_max : ℝ) (hκmin0 : 0 < κ_min) (hκmax0 : 0 ≤ κ_max)
    (hκ_lo : ∀ y ∈ tsupport χtd, κ_min ≤ κtd_fn y)
    (hκ_bdd : ∀ y, |κtd_fn y| ≤ κ_max)
    (hκ_inv_eq : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1)
    (atd : C87.ChartSpace n → ℂ)
    (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    (data : BoundaryCoords.ChartDiffData n p q)
    (D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (hD1T_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => D1Tantd i y a b))
    (hD1T_cs : ∀ i a b, HasCompactSupport (fun y => D1Tantd i y a b))
    (hD1Z_cd : ∀ a b, ContDiff ℝ ∞ (fun y => D1Zerotd y a b))
    (hD1Z_cs : ∀ a b, HasCompactSupport (fun y => D1Zerotd y a b))
    (D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (hD2T_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => D2Tantd i y a b))
    (hD2T_cs : ∀ i a b, HasCompactSupport (fun y => D2Tantd i y a b))
    (hD2Z_cd : ∀ a b, ContDiff ℝ ∞ (fun y => D2Zerotd y a b))
    (hD2Z_cs : ∀ a b, HasCompactSupport (fun y => D2Zerotd y a b))
    (G_W G_Φ G_tot_sch T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ)
    (F_dbar : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
    (F_vartheta : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
    (hGW : ∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b))
    (hGΦ : ∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b))
    (hGt : ∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b))
    (hFd : ∀ a', SliceCCInfOnHalfSpace (F_dbar a') ∧ MemLp (F_dbar a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hFv : ∀ a'', SliceCCInfOnHalfSpace (F_vartheta a'') ∧ MemLp (F_vartheta a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hΦ_eq : ∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m χtd (G_W b) y)
    (hΦ_out : ∀ b y, y.2 < 0 → y ∉ tsupport χtd → G_Φ b y = 0)
    (hGt_eq : ∀ b y, y.2 < 0 → G_tot_sch b y = (κtd_fn y : ℂ) * G_Φ b y)
    (hT_eq : ∀ b y, y.2 < 0 → T_Gtot b y = T_tan r δ m χtd (G_tot_sch b) y)
    (hT_out : ∀ b y, y ∉ tsupport χtd → T_Gtot b y = 0)
    (hFd_eq_DW1 : ∀ a' w, w.2 < 0 →
      (χtd w : ℂ) * F_dbar a' w =
        (χtd w : ℂ) * evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_W a' w)
    (hFv_eq_DW2 : ∀ a'' w, w.2 < 0 →
      (χtd w : ℂ) * F_vartheta a'' w =
        (χtd w : ℂ) * evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'' w)
    (hDΦs1_mem : ∀ a', MemLp (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hDΦs2_mem : ∀ a'', MemLp (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (C_l2_1 C_l2_2 Cd1 Cl1 Cd2 Cl2 : ℝ)
    (hCd1 : 0 ≤ Cd1) (hCl1 : 0 ≤ Cl1) (hCd2 : 0 ≤ Cd2) (hCl2 : 0 ≤ Cl2)
    (h_l2_1 : ∀ a' : FormIdx n p (q + 1), normSqH (fun y =>
        evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y -
        T_tan r δ m χtd (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_W a') y) ≤
      C_l2_1 * (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
        ∑ c' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar c')) +
        ∑ c'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta c''))))
    (h_l2_2 : ∀ a'' : FormIdx n p (q - 1), normSqH (fun y =>
        evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y -
        T_tan r δ m χtd (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'') y) ≤
      C_l2_2 * (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
        ∑ c' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar c')) +
        ∑ c'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta c''))))
    (h_adj_1 : ∀ {τ : ℝ}, 0 < τ → ∀ a' : FormIdx n p (q + 1),
      |(∫ y in C83.W9.HalfSpaceOpen n, F_dbar a' y * starRingEnd ℂ
          ((κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd
              (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a' y -
            T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
              evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' w) y) ∂volume).re| ≤
        τ * (∑ c' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ c') +
              ∑ c'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ c'')) +
          ((4 * τ)⁻¹ * Cd1 + Cl1) *
            (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar a')) +
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c))))
    (h_adj_2 : ∀ {τ : ℝ}, 0 < τ → ∀ a'' : FormIdx n p (q - 1),
      |(∫ y in C83.W9.HalfSpaceOpen n, F_vartheta a'' y * starRingEnd ℂ
          ((κtd_fn y : ℂ) * evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd
              (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'' y -
            T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
              evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' w) y) ∂volume).re| ≤
        τ * (∑ c' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ c') +
              ∑ c'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ c'')) +
          ((4 * τ)⁻¹ * Cd2 + Cl2) *
            (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta a'')) +
              ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W c)))) :
    let D1_Φ := fun a' => evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a'
    let D2_Φ := fun a'' => evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a''
    let D1_Φs := fun a' => evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'
    let D2_Φs := fun a'' => evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a''
    let N1 : ℝ := (Fintype.card (FormIdx n p (q + 1)) : ℝ)
    let N2 : ℝ := (Fintype.card (FormIdx n p (q - 1)) : ℝ)
    let τA : ℝ := κ_min / 4
    let τB : ℝ := κ_min / (4 * (N1 + N2 + 1))
    let K1 : ℝ := (4 * τA)⁻¹ * κ_max ^ 2 * N1 * C_l2_1
    let K2 : ℝ := (4 * τA)⁻¹ * κ_max ^ 2 * N2 * C_l2_2
    let M1 : ℝ := (4 * τB)⁻¹ * Cd1 + Cl1
    let M2 : ℝ := (4 * τB)⁻¹ * Cd2 + Cl2
    let C_pre : ℝ := 2 * (K1 + K2 + M1 * (N1 + 1) + M2 * (N2 + 1))
    (∑ a' : FormIdx n p (q + 1), (∫ y in C83.W9.HalfSpaceOpen n, (D1_Φ a' y * starRingEnd ℂ (D1_Φ a' y)) * (κtd_fn y : ℂ) ∂volume).re) +
      (∑ a'' : FormIdx n p (q - 1), (∫ y in C83.W9.HalfSpaceOpen n, (D2_Φ a'' y * starRingEnd ℂ (D2_Φ a'' y)) * (κtd_fn y : ℂ) ∂volume).re) +
      (∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n, (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ) ∂volume).re) ≤
    2 * ((∑ a' : FormIdx n p (q + 1), (∫ y in C83.W9.HalfSpaceOpen n, (F_dbar a' y * starRingEnd ℂ (D1_Φs a' y)) * (κtd_fn y : ℂ) ∂volume).re) +
      (∑ a'' : FormIdx n p (q - 1), (∫ y in C83.W9.HalfSpaceOpen n, (F_vartheta a'' y * starRingEnd ℂ (D2_Φs a'' y)) * (κtd_fn y : ℂ) ∂volume).re) +
      (∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n, (G_W b y * starRingEnd ℂ ((κtd_inv y : ℂ) * T_Gtot b y)) * (κtd_fn y : ℂ) ∂volume).re)) +
      C_pre * (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
        ∑ c' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar c')) +
        ∑ c'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta c''))) := by
  intro D1_Φ D2_Φ D1_Φs D2_Φs N1 N2 τA τB K1 K2 M1 M2 C_pre
  have hr_le : r ≤ r_prev + ε := hr_hi.trans (by linarith)
  have hm : r ≤ (2 * m : ℝ) := hr_le.trans hre_le
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hτA : 0 < τA := by dsimp only [τA]; positivity
  have hτB : 0 < τB := by
    dsimp only [τB, N1, N2]
    exact div_pos hκmin0 (mul_pos (by norm_num) (by positivity))
  have hD1Φ_p := fun a' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
    data.S1 D1Tantd D1Zerotd hD1T_cd hD1T_cs hD1Z_cd hD1Z_cs G_Φ hGΦ a'
  have hD1W_p := fun a' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
    data.S1 D1Tantd D1Zerotd hD1T_cd hD1T_cs hD1Z_cd hD1Z_cs G_W hGW a'
  have hD2Φ_p := fun a'' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
    data.S2 D2Tantd D2Zerotd hD2T_cd hD2T_cs hD2Z_cd hD2Z_cs G_Φ hGΦ a''
  have hD2W_p := fun a'' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
    data.S2 D2Tantd D2Zerotd hD2T_cd hD2T_cs hD2Z_cd hD2Z_cs G_W hGW a''
  let SW := ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b))
  let SD := ∑ c' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_dbar c'))
  let SV := ∑ c'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_vartheta c''))
  let D1 : ℝ := ∑ c' : FormIdx n p (q + 1), normSqH (D1_Φ c')
  let D2 : ℝ := ∑ c'' : FormIdx n p (q - 1), normSqH (D2_Φ c'')
  let D12_norm : ℝ := D1 + D2
  have hSW0 : 0 ≤ SW := Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have hSD0 : 0 ≤ SD := Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have hSV0 : 0 ≤ SV := Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have hD10 : 0 ≤ D1 := Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have hD20 : 0 ≤ D2 := Finset.sum_nonneg fun _ _ => normSqH_nonneg _
  have hp1 := q1_comm_deg_piece S r_prev r m hm hδ τA τB hτA χtd κtd_fn κtd_inv hχtd_cd hχtd_cs
    κ_max hκmax0 hκ_bdd hκC_cd hκC_cs atd data.S1 D1Tantd D1Zerotd G_W G_Φ T_Gtot F_dbar hFd
    (fun a' => (hD1Φ_p a').1) (fun a' => (hD1Φ_p a').2) (fun a' => (hD1W_p a').1) (fun a' => (hD1W_p a').2)
    hDΦs1_mem hFd_eq_DW1 (C_l2_1 * (SW + SD + SV)) D12_norm SW Cd1 Cl1
    h_l2_1 (fun a' => h_adj_1 hτB a')
  have hp2 := q1_comm_deg_piece S r_prev r m hm hδ τA τB hτA χtd κtd_fn κtd_inv hχtd_cd hχtd_cs
    κ_max hκmax0 hκ_bdd hκC_cd hκC_cs atd data.S2 D2Tantd D2Zerotd G_W G_Φ T_Gtot F_vartheta hFv
    (fun a'' => (hD2Φ_p a'').1) (fun a'' => (hD2Φ_p a'').2) (fun a'' => (hD2W_p a'').1) (fun a'' => (hD2W_p a'').2)
    hDΦs2_mem hFv_eq_DW2 (C_l2_2 * (SW + SD + SV)) D12_norm SW Cd2 Cl2
    h_l2_2 (fun a'' => h_adj_2 hτB a'')
  have hL_κ : κ_min * D12_norm ≤
      (∑ a' : FormIdx n p (q + 1), (∫ y in C83.W9.HalfSpaceOpen n, (D1_Φ a' y * starRingEnd ℂ (D1_Φ a' y)) * (κtd_fn y : ℂ) ∂volume).re) +
      (∑ a'' : FormIdx n p (q - 1), (∫ y in C83.W9.HalfSpaceOpen n, (D2_Φ a'' y * starRingEnd ℂ (D2_Φ a'' y)) * (κtd_fn y : ℂ) ∂volume).re) := by
    have hDΦ_lb : ∀ {Ideg : Type} [Fintype Ideg] (S_deg : Matrix Ideg (FormIdx n p q) ℂ)
        (DTan_deg : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
        (DZero_deg : C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
        (h_cd : ∀ a, ContDiff ℝ ∞ (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a))
        (h_cs : ∀ a, HasCompactSupport (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a)),
        κ_min * ∑ a : Ideg, normSqH (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a) ≤
          ∑ a : Ideg, (∫ y in C83.W9.HalfSpaceOpen n,
            (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a y *
              starRingEnd ℂ (evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a y)) *
              (κtd_fn y : ℂ) ∂volume).re := by
      intro Ideg _ S_deg DTan_deg DZero_deg h_cd h_cs
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ => ?_
      let F := evalFirstOrderOp S.hn atd S_deg DTan_deg DZero_deg G_Φ a
      have hF_mem : MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
        ((h_cd a).continuous.memLp_of_hasCompactSupport (h_cs a) : MemLp _ 2 volume).restrict _
      have hInt : IntegrableOn (fun y => (F y * starRingEnd ℂ (F y)) * (κtd_fn y : ℂ))
          (C83.W9.HalfSpaceOpen n) volume :=
        integrableOn_mul_conj_realWeight hκC_cd hκC_cs hF_mem hF_mem
      have h_re_int := re_integral_mul_conj_realWeight hInt
      have h_norm_int := normSqH_eq_integral_norm_sq hF_mem
      rw [h_re_int, h_norm_int, ← MeasureTheory.integral_const_mul]
      have hF_out : ∀ y ∈ C83.W9.HalfSpaceOpen n, y ∉ tsupport χtd → F y = 0 := by
        intro y hy hy_ts
        have hH_out : IsOpen ((tsupport χtd)ᶜ ∩ C83.W9.HalfSpaceOpen n) :=
          (isClosed_tsupport χtd).isOpen_compl.inter (isOpen_lt continuous_snd continuous_const)
        have hev : ∀ b, G_Φ b =ᶠ[𝓝 y] fun _ => (0 : ℂ) := fun b =>
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨(tsupport χtd)ᶜ ∩ C83.W9.HalfSpaceOpen n, hH_out.mem_nhds ⟨hy_ts, hy⟩,
              fun w hw => hΦ_out b w hw.2 hw.1⟩
        have hderiv0 : ∀ μ b, C87.partialChart μ (G_Φ b) y = 0 := fun μ b => by
          simp [C87.partialChart, (hev b).fderiv_eq]
        unfold F evalFirstOrderOp BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv
        simp only [hderiv0, Matrix.mulVec, dotProduct, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
        simp [hΦ_out _ y hy hy_ts]
      have hInt_Fκ : IntegrableOn (fun y => ‖F y‖ ^ 2 * κtd_fn y) (C83.W9.HalfSpaceOpen n) volume :=
        (Complex.reCLM.integrable_comp hInt).congr (Filter.Eventually.of_forall fun y => by
          change (F y * starRingEnd ℂ (F y) * (κtd_fn y : ℂ)).re = ‖F y‖ ^ 2 * κtd_fn y
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re])
      have hInt_κF : IntegrableOn (fun y => κ_min * ‖F y‖ ^ 2) (C83.W9.HalfSpaceOpen n) volume :=
        (normSq_integrableOn hF_mem).const_mul κ_min
      refine MeasureTheory.setIntegral_mono_on hInt_κF hInt_Fκ (measurableSet_halfSpaceOpen n) fun y hy => ?_
      by_cases hy_ts : y ∈ tsupport χtd
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hκ_lo y hy_ts) (sq_nonneg _)
      · simp [hF_out y hy hy_ts]
    change κ_min * (D1 + D2) ≤ _
    rw [mul_add]
    exact add_le_add
      (hDΦ_lb data.S1 D1Tantd D1Zerotd (fun a' => (hD1Φ_p a').1) (fun a' => (hD1Φ_p a').2))
      (hDΦ_lb data.S2 D2Tantd D2Zerotd (fun a'' => (hD2Φ_p a'').1) (fun a'' => (hD2Φ_p a'').2))
  have hL0_nonneg : 0 ≤ ∑ b : FormIdx n p q,
      (∫ y in C83.W9.HalfSpaceOpen n, (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ) ∂volume).re := by
    refine Finset.sum_nonneg fun b _ => ?_
    have hGb_mem : MemLp (G_Φ b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hGΦ b).1.continuous.memLp_of_hasCompactSupport (hGΦ b).2 : MemLp _ 2 volume).restrict _
    have hInt : IntegrableOn (fun y => (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ))
        (C83.W9.HalfSpaceOpen n) volume :=
      integrableOn_mul_conj_realWeight hκC_cd hκC_cs hGb_mem hGb_mem
    rw [re_integral_mul_conj_realWeight hInt]
    exact MeasureTheory.integral_nonneg fun y => mul_nonneg (sq_nonneg _) (hκ_nn y)
  have hL0_eq :
      ∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n, (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ) ∂volume).re =
      ∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n,
        (G_W b y * starRingEnd ℂ ((κtd_inv y : ℂ) * T_Gtot b y)) * (κtd_fn y : ℂ) ∂volume).re := by
    refine Finset.sum_congr rfl fun b _ => congrArg Complex.re ?_
    have hGW_mem : MemLp (G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hGW b).1.continuous.memLp_of_hasCompactSupport (hGW b).2 : MemLp _ 2 volume).restrict _
    have hGt_mem : MemLp (G_tot_sch b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hGt b).1.continuous.memLp_of_hasCompactSupport (hGt b).2 : MemLp _ 2 volume).restrict _
    have h1_mem : MemLp (fun w => (χtd w : ℂ) * G_W b w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs hGW_mem
    have h2_mem : MemLp (fun w => (χtd w : ℂ) * G_tot_sch b w) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hχC_cd hχC_cs hGt_mem
    have hsym0 := TangentialBesselOp.tanBesselL2_symm_halfSpace r m hm hδ h1_mem h2_mem
    have heqL : (∫ y in C83.W9.HalfSpaceOpen n, (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ) ∂volume) =
        ∫ y in C83.W9.HalfSpaceOpen n,
          TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_W b w) y *
            starRingEnd ℂ ((fun w => (χtd w : ℂ) * G_tot_sch b w) y) ∂volume := by
      refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
      have hGt_conj : (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ) =
          G_Φ b y * starRingEnd ℂ (G_tot_sch b y) := by
        rw [hGt_eq b y hy, map_mul, Complex.conj_ofReal]
        ring
      rw [hGt_conj, hΦ_eq b y hy]
      dsimp only [T_tan]; simp only [map_mul, Complex.conj_ofReal]; ring
    have heqR : (∫ y in C83.W9.HalfSpaceOpen n,
          (G_W b y * starRingEnd ℂ ((κtd_inv y : ℂ) * T_Gtot b y)) * (κtd_fn y : ℂ) ∂volume) =
        ∫ y in C83.W9.HalfSpaceOpen n,
          ((χtd y : ℂ) * G_W b y) *
            starRingEnd ℂ (TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch b w) y) ∂volume := by
      refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
      by_cases hy_ts : y ∈ tsupport χtd
      · rw [hT_eq b y hy]
        have h1C : (κtd_inv y : ℂ) * (κtd_fn y : ℂ) = 1 := by
          have := hκ_inv_eq y hy_ts
          exact_mod_cast (by linarith : κtd_inv y * κtd_fn y = 1)
        dsimp only [T_tan]; simp only [map_mul, Complex.conj_ofReal]
        calc (G_W b y * ((κtd_inv y : ℂ) * ((χtd y : ℂ) *
              starRingEnd ℂ (TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch b w) y)))) *
              (κtd_fn y : ℂ)
            = ((κtd_inv y : ℂ) * (κtd_fn y : ℂ)) * (((χtd y : ℂ) * G_W b y) *
                starRingEnd ℂ (TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * G_tot_sch b w) y)) := by ring
          _ = _ := by rw [h1C, one_mul]
      · have hχ0 : χtd y = 0 := image_eq_zero_of_notMem_tsupport hy_ts
        simp [hT_out b y hy_ts, hχ0]
    rw [heqL, heqR, hsym0]
  exact q1_core_scalar_combine hκmin0 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hCd1 hCl1 hCd2 hCl2 hD10 hD20 hSW0 hSD0 hSV0 rfl rfl
    hp1 hp2 hL_κ hL0_nonneg hL0_eq

private lemma q1_eval_match_ts {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (χtd η₁ : C87.ChartSpace n → ℝ)
    (hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (atd : C87.ChartSpace n → ℂ)
    (hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ))
    {Ideg : Type} (S_mat : Matrix Ideg (FormIdx n p q) ℂ)
    (DT_uc : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DZ_uc : C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DT_td : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DZ_td : C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (hDT_eq : ∀ i y, y ∈ sys.Ψ '' sys.Uc → DT_td i y = (η₁ y : ℂ) • DT_uc i y)
    (hDZ_eq : ∀ y, y ∈ sys.Ψ '' sys.Uc → DZ_td y = (η₁ y : ℂ) • DZ_uc y)
    (u : PQForm n p q) (g : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hg_eq : ∀ b y, y.2 < 0 → g b y = C83.W9.tildeCoeff sys u b.1 b.2 y)
    (a : Ideg) {y : C87.ChartSpace n} (hy : y.2 < 0) (hy_ts : y ∈ tsupport χtd) :
    evalFirstOrderOp S.hn (fun w => (sys.aFn w : ℂ)) S_mat DT_uc DZ_uc
        (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y =
      evalFirstOrderOp S.hn atd S_mat DT_td DZ_td g a y := by
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  have hyUc := hχtd_ts_img hy_ts
  have hev : ∀ b, C83.W9.tildeCoeff sys u b.1 b.2 =ᶠ[𝓝 y] g b := fun b =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, fun w hw => (hg_eq b w hw).symm⟩
  have hderiv : ∀ μ b, C87.partialChart μ (C83.W9.tildeCoeff sys u b.1 b.2) y = C87.partialChart μ (g b) y :=
    fun μ b => by simp [C87.partialChart, (hev b).fderiv_eq]
  have hatd_y : atd y = (sys.aFn y : ℂ) := by
    rw [hatd_def y hyUc, hη₁_ts y hy_ts, Complex.ofReal_one, one_mul]
  have hDT_y : ∀ i, DT_td i y = DT_uc i y := fun i => by
    rw [hDT_eq i y hyUc, hη₁_ts y hy_ts, Complex.ofReal_one, one_smul]
  have hDZ_y : DZ_td y = DZ_uc y := by
    rw [hDZ_eq y hyUc, hη₁_ts y hy_ts, Complex.ofReal_one, one_smul]
  unfold evalFirstOrderOp BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv
  simp only [hderiv, hatd_y, hDT_y, hDZ_y, hg_eq _ y hy]

private lemma q1_eval_zero_out {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (χtd : C87.ChartSpace n → ℝ) (atd : C87.ChartSpace n → ℂ)
    {Ideg : Type} (S_mat : Matrix Ideg (FormIdx n p q) ℂ)
    (DT_uc : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DZ_uc : C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DT_td : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (DZ_td : C87.ChartSpace n → Matrix Ideg (FormIdx n p q) ℂ)
    (u : PQForm n p q) (g : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hg_eq : ∀ b y, y.2 < 0 → g b y = C83.W9.tildeCoeff sys u b.1 b.2 y)
    (hg_out : ∀ b y, y.2 < 0 → y ∉ tsupport χtd → g b y = 0)
    (a : Ideg) {y : C87.ChartSpace n} (hy : y.2 < 0) (hy_ts : y ∉ tsupport χtd) :
    evalFirstOrderOp S.hn (fun w => (sys.aFn w : ℂ)) S_mat DT_uc DZ_uc
        (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y = 0 ∧
      evalFirstOrderOp S.hn atd S_mat DT_td DZ_td g a y = 0 := by
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  have hH_out : IsOpen ((tsupport χtd)ᶜ ∩ {w : C87.ChartSpace n | w.2 < 0}) :=
    (isClosed_tsupport χtd).isOpen_compl.inter hH_open
  have hev_g : ∀ b : FormIdx n p q, g b =ᶠ[𝓝 y] fun _ => (0 : ℂ) := fun b =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, hH_out.mem_nhds ⟨hy_ts, hy⟩, fun w hw => hg_out b w hw.2 hw.1⟩
  have hev_tc : ∀ b : FormIdx n p q, C83.W9.tildeCoeff sys u b.1 b.2 =ᶠ[𝓝 y] fun _ => (0 : ℂ) := fun b =>
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨_, hH_out.mem_nhds ⟨hy_ts, hy⟩, fun w hw => by rw [← hg_eq b w hw.2]; exact hg_out b w hw.2 hw.1⟩
  have hdg : ∀ μ (b : FormIdx n p q), C87.partialChart μ (g b) y = 0 := fun μ b => by
    simp [C87.partialChart, (hev_g b).fderiv_eq]
  have hdt : ∀ μ (b : FormIdx n p q), C87.partialChart μ (C83.W9.tildeCoeff sys u b.1 b.2) y = 0 := fun μ b => by
    simp [C87.partialChart, (hev_tc b).fderiv_eq]
  have hg0 : ∀ b : FormIdx n p q, g b y = 0 := fun b => hg_out b y hy hy_ts
  have htc0 : ∀ b : FormIdx n p q, C83.W9.tildeCoeff sys u b.1 b.2 y = 0 := fun b => by
    rw [← hg_eq b y hy]; exact hg0 b
  constructor
  · unfold evalFirstOrderOp BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv
    simp [hdt, htc0, Matrix.mulVec, dotProduct]
  · unfold evalFirstOrderOp BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv
    simp [hdg, hg0, Matrix.mulVec, dotProduct]

private lemma q1_tildeCoeff_tanBesselL2_lintegral_eq {n : ℕ} {Ideg : Type} [Fintype Ideg]
    (t δ : ℝ) (m : ℕ) (hδ : 0 < δ) (ht : t ≤ (2 * m : ℝ))
    (f : Ideg → C87.ChartSpace n → ℂ) (g : Ideg → C87.ChartSpace n → ℂ)
    (hg : ∀ a, SliceCCInfOnHalfSpace (g a) ∧ MemLp (g a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (heq : ∀ a y, y.2 ≤ 0 → g a y = f a y) :
    (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : Ideg,
        ‖TangentialBesselOp.tanBesselL2 t δ m (f a) y‖ₑ ^ 2 ∂volume).toReal =
      ∑ a : Ideg, normSqH (TangentialBesselOp.tanBesselL2 t δ m (g a)) := by
  have hcongr_l :
      (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : Ideg,
          ‖TangentialBesselOp.tanBesselL2 t δ m (f a) y‖ₑ ^ 2 ∂volume) =
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : Ideg,
          ‖TangentialBesselOp.tanBesselL2 t δ m (g a) y‖ₑ ^ 2 ∂volume := by
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_halfSpaceOpen n)] with y hy
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [tanBesselL2_eq_of_eqOn_halfSpace t δ m hδ ht (hg a).1 (fun w hw => (heq a w hw.le).symm) hy]
  rw [hcongr_l]
  exact toReal_lintegral_sum_eq_sum_normSqH _ fun a =>
    (memLp_tanBesselL2_halfSpace t m ht hδ (hg a).2).1

private lemma q1_tanBessel_chart_coeffs_match {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (r δ : ℝ) (m : ℕ) (hδ : 0 < δ) (hm0 : r ≤ (2 * m : ℝ))
    (χ χ₁ : Cn n → ℝ) (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    (χtd η₁ κtd_fn κtd_inv : C87.ChartSpace n → ℝ)
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)))
    (hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)))
    (hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y)
    (hκi_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_inv y = η₁ y * (sys.tildeKappa y)⁻¹)
    (W : PQForm n p q)
    (G_W G_Φ G_tot_sch T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hGW_cd : ∀ b, ContDiff ℝ ∞ (G_W b))
    (hGW_eq : ∀ b y, y.2 ≤ 0 → G_W b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) b.1 b.2 y)
    (hGΦ_eq_T : ∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m χtd (G_W b) y)
    (hGt_cd : ∀ b, ContDiff ℝ ∞ (G_tot_sch b))
    (hGt_eq : ∀ b y, y.2 < 0 → G_tot_sch b y = (κtd_fn y : ℂ) * G_Φ b y)
    (hTG_eq : ∀ b y, y.2 < 0 → T_Gtot b y = T_tan r δ m χtd (G_tot_sch b) y)
    (hTG_out : ∀ b y, y ∉ tsupport χtd → T_Gtot b y = 0) :
    let Φ := TangentialBesselOp.locFormTanBessel S sys r δ m χ W
    let Φ_star := tanBesselMetricAdjoint S sys r δ m χ Φ
    (∀ b (y : C87.ChartSpace n), y.2 < 0 → G_Φ b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y) ∧
    (∀ b (y : C87.ChartSpace n), y.2 < 0 → (κtd_inv y : ℂ) * T_Gtot b y = C83.W9.tildeCoeff sys Φ_star b.1 b.2 y) := by
  classical
  intro Φ Φ_star
  let W₁ : PQForm n p q := fun z => (χ₁ z : ℂ) • W z
  have hΦ_tc_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → G_Φ b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y := by
    intro b y hy
    rw [hGΦ_eq_T b y hy]
    have h1_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGW_cd b)) hχC_cs.mul_right
    have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
        C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • W z) b.1 b.2 w = (χtd w : ℂ) * G_W b w := by
      intro w hw
      rw [hGW_eq b w hw.le]
      by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
      · have htc1 : C83.W9.tildeCoeff sys W₁ b.1 b.2 w = sys.coeffIJ W₁ b.1 b.2 (sys.Ψinv w) := by
          dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
        have htc2 : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • W z) b.1 b.2 w =
            sys.coeffIJ (fun z => (χ z : ℂ) • W z) b.1 b.2 (sys.Ψinv w) := by
          dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
        rw [htc1, htc2, ← coeffIJ_smul_at sys (χtd w : ℂ) W₁ b.1 b.2 (sys.Ψinv w)]
        refine coeffIJ_congr_at sys b.1 b.2 ?_
        have hχw : χtd w = χ (sys.Ψinv w) := hχtd_in w hwUc
        dsimp only [W₁]
        rw [hχw, smul_smul]
        by_cases hts : sys.Ψinv w ∈ tsupport χ
        · rw [hχ_eq _ hts, Complex.ofReal_one, mul_one]
        · simp [image_eq_zero_of_notMem_tsupport hts]
      · have hχw : χtd w = 0 := hχtd_out w hwUc
        have htc2 : C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • W z) b.1 b.2 w = 0 := by
          dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, false_and, ↓reduceIte]
        rw [htc2, hχw, Complex.ofReal_zero, zero_mul]
    dsimp only [T_tan]
    rw [← tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 h1_sl heq_w hy]
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · have hzUc := sys.mapsTo_Ψinv hyUc
      have hχy : χtd y = χ (sys.Ψinv y) := hχtd_in y hyUc
      have htc : C83.W9.tildeCoeff sys Φ b.1 b.2 y = sys.coeffIJ Φ b.1 b.2 (sys.Ψinv y) := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, hy.le, and_self, ↓reduceIte]
      rw [hχy, htc]
      dsimp only [Φ, TangentialBesselOp.locFormTanBessel]
      rw [coeffIJ_ofCoeff_pqForm sys hzUc]
      simp only [hzUc, ↓reduceIte, sys.right_inv hyUc]
    · have hχy : χtd y = 0 := hχtd_out y hyUc
      have htc : C83.W9.tildeCoeff sys Φ b.1 b.2 y = 0 := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]
      rw [hχy, htc, Complex.ofReal_zero, zero_mul]
  refine ⟨hΦ_tc_eq, fun b y hy => ?_⟩
  by_cases hy_ts : y ∈ tsupport χtd
  · rw [hTG_eq b y hy]
    have hyUc := hχtd_ts_img hy_ts
    have hzUc := sys.mapsTo_Ψinv hyUc
    have hκi_val : κtd_inv y = (sys.tildeKappa y)⁻¹ := by
      rw [hκi_def y hyUc, hη₁_ts y hy_ts, one_mul]
    have h2_sl := sliceCCInf_of_contDiff_hasCompactSupport (hχC_cd.mul (hGt_cd b)) hχC_cs.mul_right
    have heq_w : ∀ w : C87.ChartSpace n, w.2 < 0 →
        C83.W9.tildeCoeff sys (fun z => if z ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • Φ z else 0) b.1 b.2 w =
          (χtd w : ℂ) * G_tot_sch b w := by
      intro w hw
      by_cases hw_ts : w ∈ tsupport χtd
      · have hwUc := hχtd_ts_img hw_ts
        have hzwUc := sys.mapsTo_Ψinv hwUc
        have hκw : κtd_fn w = sys.tildeKappa w := by rw [hκ_def w hwUc, hη₁_ts w hw_ts, one_mul]
        have hχw : χtd w = χ (sys.Ψinv w) := hχtd_in w hwUc
        rw [hGt_eq b w hw, hκw, hΦ_tc_eq b w hw]
        have htc : C83.W9.tildeCoeff sys (fun z => if z ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • Φ z else 0) b.1 b.2 w =
            (C87.frameCoeff (fun a => sys.L a (sys.Ψinv w))
              (if sys.Ψinv w ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ (sys.Ψinv w)) * χ (sys.Ψinv w) : ℝ) : ℂ) • Φ (sys.Ψinv w) else 0)).coeff b.1 b.2 := by
          dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]; rfl
        have htc_Φ : C83.W9.tildeCoeff sys Φ b.1 b.2 w =
            (C87.frameCoeff (fun a => sys.L a (sys.Ψinv w)) (Φ (sys.Ψinv w))).coeff b.1 b.2 := by
          dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]; rfl
        rw [htc, htc_Φ]
        simp only [hzwUc, ↓reduceIte, sys.right_inv hwUc, C87.frameCoeff_smul, FormFiber.coeff_smul, Complex.ofReal_mul, hχw]
        ring
      · have hχ0 : χtd w = 0 := image_eq_zero_of_notMem_tsupport hw_ts
        rw [hχ0, Complex.ofReal_zero, zero_mul]
        by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
        · have htc : C83.W9.tildeCoeff sys (fun z => if z ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • Φ z else 0) b.1 b.2 w =
              sys.coeffIJ (fun z => if z ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • Φ z else 0) b.1 b.2 (sys.Ψinv w) := by
            dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, hw.le, and_self, ↓reduceIte]
          have hχz0 : χ (sys.Ψinv w) = 0 := by
            rw [← hχtd_in w hwUc, hχ0]
          rw [htc]
          exact coeffIJ_zero_at sys _ b.1 b.2 (by simp [hχz0])
        · dsimp only [C83.W9.tildeCoeff]; simp only [hwUc, false_and, ↓reduceIte]
    dsimp only [T_tan]
    rw [← tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 h2_sl heq_w hy]
    have htc : C83.W9.tildeCoeff sys Φ_star b.1 b.2 y = sys.coeffIJ Φ_star b.1 b.2 (sys.Ψinv y) := by
      dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, hy.le, and_self, ↓reduceIte]
    have hχy : χtd y = χ (sys.Ψinv y) := hχtd_in y hyUc
    rw [htc]
    dsimp only [Φ_star, tanBesselMetricAdjoint]
    rw [coeffIJ_ofCoeff_pqForm sys hzUc]
    simp only [hzUc, ↓reduceIte, sys.right_inv hyUc, hκi_val, hχy]
    push_cast; ring
  · rw [hTG_out b y hy_ts, mul_zero]
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · have htc : C83.W9.tildeCoeff sys Φ_star b.1 b.2 y = sys.coeffIJ Φ_star b.1 b.2 (sys.Ψinv y) := by
        dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, hy.le, and_self, ↓reduceIte]
      have hχz0 : χ (sys.Ψinv y) = 0 := by
        rw [← hχtd_in y hyUc]; exact image_eq_zero_of_notMem_tsupport hy_ts
      have hΦs0 : Φ_star (sys.Ψinv y) = 0 := by
        dsimp only [Φ_star, tanBesselMetricAdjoint]
        refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
        simp only [sys.mapsTo_Ψinv hyUc, ↓reduceIte, hχz0, Complex.ofReal_zero, zero_div, zero_mul]
      rw [htc]
      exact (coeffIJ_zero_at sys _ b.1 b.2 hΦs0).symm
    · dsimp only [C83.W9.tildeCoeff]; simp only [hyUc, false_and, ↓reduceIte]

private lemma q1_tanBessel_dbar_vartheta_match {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    (χtd η₁ : C87.ChartSpace n → ℝ)
    (hχtd_ts_Ky : tsupport χtd ⊆ sys.Ψ '' tsupport χ)
    (hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (atd : C87.ChartSpace n → ℂ)
    (hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ))
    (data : BoundaryCoords.ChartDiffData n p q)
    (D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y)
    (hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y)
    (hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y)
    (hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y)
    (W : PQForm n p q) (hW_sm : C83.W9.SmoothOnClosureW9 S.Ω W)
    (hW₁_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • W z))
    (hW₁_van_Uc : C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc (fun z => (χ₁ z : ℂ) • W z))
    (hchart_dbar_theta : ∀ (u : PQForm n p q), C83.W9.SmoothOnClosureW9 S.Ω u →
      C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u →
        ∀ y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω),
          (∀ (a : FormIdx n p (q + 1)),
              C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y =
                BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y) ∧
            ∀ (a : FormIdx n p (q - 1)),
              C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y =
                BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y)
    (G_W : FormIdx n p q → C87.ChartSpace n → ℂ)
    (F_dbar : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
    (F_vartheta : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
    (hGW_eq : ∀ b y, y.2 ≤ 0 → G_W b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) b.1 b.2 y)
    (hFd_eq : ∀ a' y, y.2 ≤ 0 → F_dbar a' y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a'.1 a'.2 y)
    (hFv_eq : ∀ a'' y, y.2 ≤ 0 → F_vartheta a'' y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a''.1 a''.2 y) :
    (∀ a' y, y.2 < 0 → y ∈ tsupport χtd →
      F_dbar a' y = evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_W a' y) ∧
    (∀ a'' y, y.2 < 0 → y ∈ tsupport χtd →
      F_vartheta a'' y = evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'' y) := by
  let W₁ : PQForm n p q := fun z => (χ₁ z : ℂ) • W z
  have hts_eq_dbar_theta := q1_dbar_vartheta_cut_eqOn_tsupport S hχ_cd hχ_eq hW_sm hW₁_sm
  have hΩ_pt : ∀ (z : Cn n), z ∈ tsupport χ → (sys.Ψ z).2 < 0 → z ∈ sys.Uc ∧ z ∈ S.Ω := by
    intro z hzts hy
    have hzUc := hU_sub (hχ_sub hzts)
    have hΨΩ : sys.Ψ z ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
      rw [sys.image_inter_Ω]; exact ⟨⟨z, hzUc, rfl⟩, hy⟩
    rcases hΨΩ with ⟨z', ⟨hz'Ω, hz'Uc⟩, hΨeq⟩
    exact ⟨hzUc, by rwa [sys.injOn_Ψ hzUc hz'Uc hΨeq.symm]⟩
  refine ⟨fun a' y hy hy_ts => ?_, fun a'' y hy hy_ts => ?_⟩
  · rw [hFd_eq a' y hy.le]
    rcases hχtd_ts_Ky hy_ts with ⟨z, hzts, rfl⟩
    obtain ⟨hzUc, hzΩ⟩ := hΩ_pt z hzts hy
    have hW₁_eval := (hchart_dbar_theta W₁ hW₁_sm hW₁_van_Uc (sys.Ψ z) ⟨z, ⟨hzUc, hzΩ⟩, rfl⟩).1 a'
    have hcoeff_eq : C83.W9.tildeCoeff sys (fun z' => (χ₁ z' : ℂ) • S.dbar W z') a'.1 a'.2 (sys.Ψ z) =
        C83.W9.tildeCoeff sys (S.dbar W₁) a'.1 a'.2 (sys.Ψ z) := by
      have hy_img : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, rfl⟩
      dsimp only [C83.W9.tildeCoeff]
      simp only [hy_img, hy.le, and_self, ↓reduceIte, sys.left_inv z hzUc]
      exact coeffIJ_congr_at sys a'.1 a'.2 (by
        rw [hχ_eq z hzts, Complex.ofReal_one, one_smul]
        exact (hts_eq_dbar_theta z ⟨hzts, hzΩ⟩).1.symm)
    rw [hcoeff_eq, hW₁_eval]
    exact q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S1
      data.D1Tan data.D1Zero D1Tantd D1Zerotd hD1T_sm hD1Z_sm W₁ G_W
      (fun b w hw => hGW_eq b w hw.le) a' hy hy_ts
  · rw [hFv_eq a'' y hy.le]
    rcases hχtd_ts_Ky hy_ts with ⟨z, hzts, rfl⟩
    obtain ⟨hzUc, hzΩ⟩ := hΩ_pt z hzts hy
    have hW₁_eval := (hchart_dbar_theta W₁ hW₁_sm hW₁_van_Uc (sys.Ψ z) ⟨z, ⟨hzUc, hzΩ⟩, rfl⟩).2 a''
    have hcoeff_eq : C83.W9.tildeCoeff sys (fun z' => (χ₁ z' : ℂ) • S.vartheta W z') a''.1 a''.2 (sys.Ψ z) =
        C83.W9.tildeCoeff sys (S.vartheta W₁) a''.1 a''.2 (sys.Ψ z) := by
      have hy_img : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hzUc, rfl⟩
      dsimp only [C83.W9.tildeCoeff]
      simp only [hy_img, hy.le, and_self, ↓reduceIte, sys.left_inv z hzUc]
      exact coeffIJ_congr_at sys a''.1 a''.2 (by
        rw [hχ_eq z hzts, Complex.ofReal_one, one_smul]
        exact (hts_eq_dbar_theta z ⟨hzts, hzΩ⟩).2.symm)
    rw [hcoeff_eq, hW₁_eval]
    exact q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S2
      data.D2Tan data.D2Zero D2Tantd D2Zerotd hD2T_sm hD2Z_sm W₁ G_W
      (fun b w hw => hGW_eq b w hw.le) a'' hy hy_ts

private lemma re_integral_three_finset_sums {α I1 I2 I3 : Type}
    [MeasurableSpace α] [Fintype I1] [Fintype I2] [Fintype I3]
    {μ : MeasureTheory.Measure α} {s : Set α}
    {f1 : I1 → α → ℂ} {f2 : I2 → α → ℂ} {f3 : I3 → α → ℂ}
    (h1 : ∀ i, IntegrableOn (f1 i) s μ)
    (h2 : ∀ i, IntegrableOn (f2 i) s μ)
    (h3 : ∀ i, IntegrableOn (f3 i) s μ) :
    (∫ y in s, (∑ i, f1 i y + ∑ i, f2 i y + ∑ i, f3 i y) ∂μ).re =
      (∑ i, (∫ y in s, f1 i y ∂μ).re) + (∑ i, (∫ y in s, f2 i y ∂μ).re) + (∑ i, (∫ y in s, f3 i y ∂μ).re) := by
  have hi12 : IntegrableOn (fun y => ∑ i, f1 i y + ∑ i, f2 i y) s μ :=
    (integrable_finsetSum Finset.univ fun i _ => h1 i).add
      (integrable_finsetSum Finset.univ fun i _ => h2 i)
  have hi3 : IntegrableOn (fun y => ∑ i, f3 i y) s μ :=
    integrable_finsetSum Finset.univ fun i _ => h3 i
  have hi1 : IntegrableOn (fun y => ∑ i, f1 i y) s μ :=
    integrable_finsetSum Finset.univ fun i _ => h1 i
  have hi2 : IntegrableOn (fun y => ∑ i, f2 i y) s μ :=
    integrable_finsetSum Finset.univ fun i _ => h2 i
  rw [MeasureTheory.integral_add hi12 hi3, MeasureTheory.integral_add hi1 hi2,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ => h1 i,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ => h2 i,
    MeasureTheory.integral_finsetSum Finset.univ fun i _ => h3 i,
    Complex.add_re, Complex.add_re, Complex.re_sum, Complex.re_sum, Complex.re_sum]

private lemma q1_tanBessel_Q1_Φ_eq {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (χtd η₁ κtd_fn : C87.ChartSpace n → ℝ)
    (hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)))
    (hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)))
    (hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y)
    (atd : C87.ChartSpace n → ℂ) (hatd_cd : ContDiff ℝ ∞ atd) (hatd_cs : HasCompactSupport atd)
    (hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ))
    (data : BoundaryCoords.ChartDiffData n p q)
    (D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (hD1T_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => D1Tantd i y a b))
    (hD1T_cs : ∀ i a b, HasCompactSupport (fun y => D1Tantd i y a b))
    (hD1Z_cd : ∀ a b, ContDiff ℝ ∞ (fun y => D1Zerotd y a b))
    (hD1Z_cs : ∀ a b, HasCompactSupport (fun y => D1Zerotd y a b))
    (D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (hD2T_cd : ∀ i a b, ContDiff ℝ ∞ (fun y => D2Tantd i y a b))
    (hD2T_cs : ∀ i a b, HasCompactSupport (fun y => D2Tantd i y a b))
    (hD2Z_cd : ∀ a b, ContDiff ℝ ∞ (fun y => D2Zerotd y a b))
    (hD2Z_cs : ∀ a b, HasCompactSupport (fun y => D2Zerotd y a b))
    (hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y)
    (hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y)
    (hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y)
    (hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y)
    (Φ : PQForm n p q) (hΦ_dpq : Φ ∈ C83.W9.DpqW9 S sys.Uc p q)
    (hq1_chart : ∀ (u ϕ : PQForm n p q), u ∈ C83.W9.DpqW9 S sys.Uc p q → ϕ ∈ C83.W9.DpqW9 S sys.Uc p q →
      S.Q1 u ϕ = ∫ y in C83.W9.HalfSpaceOpen n,
        (∑ a : FormIdx n p (q + 1), BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
            starRingEnd ℂ (BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) +
          ∑ a : FormIdx n p (q - 1), BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
            starRingEnd ℂ (BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) +
          ∑ b : FormIdx n p q, C83.W9.tildeCoeff sys u b.1 b.2 y * starRingEnd ℂ (C83.W9.tildeCoeff sys ϕ b.1 b.2 y)) *
          (sys.tildeKappa y : ℂ))
    (G_Φ : FormIdx n p q → C87.ChartSpace n → ℂ)
    (hGΦ : ∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b))
    (hΦ_tc_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → G_Φ b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y)
    (hGΦ_out : ∀ b (y : C87.ChartSpace n), y ∉ tsupport χtd → G_Φ b y = 0) :
    (S.Q1 Φ Φ).re =
      (∑ a' : FormIdx n p (q + 1), (∫ y in C83.W9.HalfSpaceOpen n,
        (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y *
          starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y)) *
          (κtd_fn y : ℂ) ∂volume).re) +
      (∑ a'' : FormIdx n p (q - 1), (∫ y in C83.W9.HalfSpaceOpen n,
        (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y *
          starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y)) *
          (κtd_fn y : ℂ) ∂volume).re) +
      (∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n,
        (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ) ∂volume).re) := by
  rw [hq1_chart Φ Φ hΦ_dpq hΦ_dpq]
  have hD1Φ_p := fun a' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
    data.S1 D1Tantd D1Zerotd hD1T_cd hD1T_cs hD1Z_cd hD1Z_cs G_Φ hGΦ a'
  have hD2Φ_p := fun a'' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn atd hatd_cd hatd_cs
    data.S2 D2Tantd D2Zerotd hD2T_cd hD2T_cs hD2Z_cd hD2Z_cs G_Φ hGΦ a''
  have hi1 : ∀ a', IntegrableOn (fun y => (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y *
      starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y)) * (κtd_fn y : ℂ))
      (C83.W9.HalfSpaceOpen n) volume := fun a' =>
    have hm := ((hD1Φ_p a').1.continuous.memLp_of_hasCompactSupport (hD1Φ_p a').2 : MemLp _ 2 volume).restrict (C83.W9.HalfSpaceOpen n)
    integrableOn_mul_conj_realWeight hκC_cd hκC_cs hm hm
  have hi2 : ∀ a'', IntegrableOn (fun y => (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y *
      starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y)) * (κtd_fn y : ℂ))
      (C83.W9.HalfSpaceOpen n) volume := fun a'' =>
    have hm := ((hD2Φ_p a'').1.continuous.memLp_of_hasCompactSupport (hD2Φ_p a'').2 : MemLp _ 2 volume).restrict (C83.W9.HalfSpaceOpen n)
    integrableOn_mul_conj_realWeight hκC_cd hκC_cs hm hm
  have hi0 : ∀ b, IntegrableOn (fun y => (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ))
      (C83.W9.HalfSpaceOpen n) volume := fun b =>
    have hm := ((hGΦ b).1.continuous.memLp_of_hasCompactSupport (hGΦ b).2 : MemLp _ 2 volume).restrict (C83.W9.HalfSpaceOpen n)
    integrableOn_mul_conj_realWeight hκC_cd hκC_cs hm hm
  have hcongr :
      (∫ y in C83.W9.HalfSpaceOpen n,
        ((∑ a' : FormIdx n p (q + 1),
            BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a' y *
              starRingEnd ℂ (BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a' y)) +
          (∑ a'' : FormIdx n p (q - 1),
            BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a'' y *
              starRingEnd ℂ (BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a'' y)) +
          (∑ b : FormIdx n p q,
            C83.W9.tildeCoeff sys Φ b.1 b.2 y * starRingEnd ℂ (C83.W9.tildeCoeff sys Φ b.1 b.2 y))) *
          (sys.tildeKappa y : ℂ) ∂volume) =
      ∫ y in C83.W9.HalfSpaceOpen n,
        ((∑ a' : FormIdx n p (q + 1),
            (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y *
              starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y)) * (κtd_fn y : ℂ)) +
          (∑ a'' : FormIdx n p (q - 1),
            (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y *
              starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y)) * (κtd_fn y : ℂ)) +
          (∑ b : FormIdx n p q, (G_Φ b y * starRingEnd ℂ (G_Φ b y)) * (κtd_fn y : ℂ))) ∂volume := by
    refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
    have h0 : ∀ b, C83.W9.tildeCoeff sys Φ b.1 b.2 y = G_Φ b y := fun b => (hΦ_tc_eq b y hy).symm
    by_cases hy_ts : y ∈ tsupport χtd
    · have hyUc := hχtd_ts_img hy_ts
      have hκ : sys.tildeKappa y = κtd_fn y := by rw [hκ_def y hyUc, hη₁_ts y hy_ts, one_mul]
      have h1 : ∀ a', BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a' y =
          evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y := fun a' =>
        q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S1
          data.D1Tan data.D1Zero D1Tantd D1Zerotd hD1T_sm hD1Z_sm Φ G_Φ hΦ_tc_eq a' hy hy_ts
      have h2 : ∀ a'', BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a'' y =
          evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y := fun a'' =>
        q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S2
          data.D2Tan data.D2Zero D2Tantd D2Zerotd hD2T_sm hD2Z_sm Φ G_Φ hΦ_tc_eq a'' hy hy_ts
      simp only [h1, h2, h0, hκ, add_mul, Finset.sum_mul]
    · have h1z : ∀ a', BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a' y = 0 ∧
          evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y = 0 := fun a' =>
        q1_eval_zero_out sys χtd atd data.S1 data.D1Tan data.D1Zero D1Tantd D1Zerotd Φ G_Φ
          hΦ_tc_eq (fun b w _ hw => hGΦ_out b w hw) a' hy hy_ts
      have h2z : ∀ a'', BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a'' y = 0 ∧
          evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y = 0 := fun a'' =>
        q1_eval_zero_out sys χtd atd data.S2 data.D2Tan data.D2Zero D2Tantd D2Zerotd Φ G_Φ
          hΦ_tc_eq (fun b w _ hw => hGΦ_out b w hw) a'' hy hy_ts
      have h0z : ∀ b, G_Φ b y = 0 := fun b => hGΦ_out b y hy_ts
      have hL1 : ∀ a', BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a' y = 0 := fun a' => (h1z a').1
      have hR1 : ∀ a', evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_Φ a' y = 0 := fun a' => (h1z a').2
      have hL2 : ∀ a'', BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ b.1 b.2) a'' y = 0 := fun a'' => (h2z a'').1
      have hR2 : ∀ a'', evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_Φ a'' y = 0 := fun a'' => (h2z a'').2
      simp only [h0, h0z, hL1, hR1, hL2, hR2, mul_zero, zero_mul, map_zero, Finset.sum_const_zero, add_zero]
  exact (congrArg Complex.re hcongr).trans (re_integral_three_finset_sums hi1 hi2 hi0)

private lemma q1_tanBessel_Q1_WΦs_eq {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (χtd η₁ κtd_fn κtd_inv : C87.ChartSpace n → ℝ)
    (hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)))
    (hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)))
    (hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y)
    (atd : C87.ChartSpace n → ℂ) (hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ))
    (data : BoundaryCoords.ChartDiffData n p q)
    (D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ)
    (D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ)
    (hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y)
    (hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y)
    (hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y)
    (hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y)
    (W₁ Φ_star : PQForm n p q)
    (hW₁_dpq : W₁ ∈ C83.W9.DpqW9 S sys.Uc p q)
    (hΦs_dpq : Φ_star ∈ C83.W9.DpqW9 S sys.Uc p q)
    (hq1_chart : ∀ (u ϕ : PQForm n p q), u ∈ C83.W9.DpqW9 S sys.Uc p q → ϕ ∈ C83.W9.DpqW9 S sys.Uc p q →
      S.Q1 u ϕ = ∫ y in C83.W9.HalfSpaceOpen n,
        (∑ a : FormIdx n p (q + 1), BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
            starRingEnd ℂ (BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) +
          ∑ a : FormIdx n p (q - 1), BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
            starRingEnd ℂ (BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) +
          ∑ b : FormIdx n p q, C83.W9.tildeCoeff sys u b.1 b.2 y * starRingEnd ℂ (C83.W9.tildeCoeff sys ϕ b.1 b.2 y)) *
          (sys.tildeKappa y : ℂ))
    (G_W T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ)
    (F_dbar : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
    (F_vartheta : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
    (hGW : ∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b))
    (hGW_eq : ∀ b y, y.2 ≤ 0 → G_W b y = C83.W9.tildeCoeff sys W₁ b.1 b.2 y)
    (hTG_cd_cs : ∀ b, ContDiff ℝ ∞ (fun z => (κtd_inv z : ℂ) * T_Gtot b z) ∧
      HasCompactSupport (fun z => (κtd_inv z : ℂ) * T_Gtot b z))
    (hTG_out : ∀ b y, y ∉ tsupport χtd → T_Gtot b y = 0)
    (hΦs_tc_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → (κtd_inv y : ℂ) * T_Gtot b y = C83.W9.tildeCoeff sys Φ_star b.1 b.2 y)
    (hFd_mem : ∀ a', MemLp (F_dbar a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hFv_mem : ∀ a'', MemLp (F_vartheta a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hFd_ts : ∀ a' y, y.2 < 0 → y ∈ tsupport χtd → F_dbar a' y = evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd G_W a' y)
    (hFv_ts : ∀ a'' y, y.2 < 0 → y ∈ tsupport χtd → F_vartheta a'' y = evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd G_W a'' y)
    (hDΦs1_mem : ∀ a', MemLp (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hDΦs2_mem : ∀ a'', MemLp (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    (S.Q1 W₁ Φ_star).re =
      (∑ a' : FormIdx n p (q + 1), (∫ y in C83.W9.HalfSpaceOpen n,
        (F_dbar a' y * starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd
          (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a' y)) * (κtd_fn y : ℂ) ∂volume).re) +
      (∑ a'' : FormIdx n p (q - 1), (∫ y in C83.W9.HalfSpaceOpen n,
        (F_vartheta a'' y * starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd
          (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'' y)) * (κtd_fn y : ℂ) ∂volume).re) +
      (∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n,
        (G_W b y * starRingEnd ℂ ((κtd_inv y : ℂ) * T_Gtot b y)) * (κtd_fn y : ℂ) ∂volume).re) := by
  rw [hq1_chart W₁ Φ_star hW₁_dpq hΦs_dpq]
  have hi1 : ∀ a', IntegrableOn (fun y => (F_dbar a' y * starRingEnd ℂ
      (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a' y)) * (κtd_fn y : ℂ))
      (C83.W9.HalfSpaceOpen n) volume := fun a' =>
    integrableOn_mul_conj_realWeight hκC_cd hκC_cs (hFd_mem a') (hDΦs1_mem a')
  have hi2 : ∀ a'', IntegrableOn (fun y => (F_vartheta a'' y * starRingEnd ℂ
      (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'' y)) * (κtd_fn y : ℂ))
      (C83.W9.HalfSpaceOpen n) volume := fun a'' =>
    integrableOn_mul_conj_realWeight hκC_cd hκC_cs (hFv_mem a'') (hDΦs2_mem a'')
  have hi0 : ∀ b, IntegrableOn (fun y => (G_W b y * starRingEnd ℂ ((κtd_inv y : ℂ) * T_Gtot b y)) * (κtd_fn y : ℂ))
      (C83.W9.HalfSpaceOpen n) volume := fun b =>
    have hm_gw : MemLp (G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hGW b).1.continuous.memLp_of_hasCompactSupport (hGW b).2 : MemLp _ 2 volume).restrict _
    have hm_tg : MemLp (fun y => (κtd_inv y : ℂ) * T_Gtot b y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hTG_cd_cs b).1.continuous.memLp_of_hasCompactSupport (hTG_cd_cs b).2 : MemLp _ 2 volume).restrict _
    integrableOn_mul_conj_realWeight hκC_cd hκC_cs hm_gw hm_tg
  have hcongr :
      (∫ y in C83.W9.HalfSpaceOpen n,
        ((∑ a' : FormIdx n p (q + 1),
            BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys W₁ b.1 b.2) a' y *
              starRingEnd ℂ (BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ_star b.1 b.2) a' y)) +
          (∑ a'' : FormIdx n p (q - 1),
            BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys W₁ b.1 b.2) a'' y *
              starRingEnd ℂ (BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ_star b.1 b.2) a'' y)) +
          (∑ b : FormIdx n p q,
            C83.W9.tildeCoeff sys W₁ b.1 b.2 y * starRingEnd ℂ (C83.W9.tildeCoeff sys Φ_star b.1 b.2 y))) *
          (sys.tildeKappa y : ℂ) ∂volume) =
      ∫ y in C83.W9.HalfSpaceOpen n,
        ((∑ a' : FormIdx n p (q + 1),
            (F_dbar a' y * starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd
              (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a' y)) * (κtd_fn y : ℂ)) +
          (∑ a'' : FormIdx n p (q - 1),
            (F_vartheta a'' y * starRingEnd ℂ (evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd
              (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'' y)) * (κtd_fn y : ℂ)) +
          (∑ b : FormIdx n p q,
            (G_W b y * starRingEnd ℂ ((κtd_inv y : ℂ) * T_Gtot b y)) * (κtd_fn y : ℂ))) ∂volume := by
    refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y hy => ?_
    have hTG_out_mul : ∀ b w, w.2 < 0 → w ∉ tsupport χtd → (κtd_inv w : ℂ) * T_Gtot b w = 0 :=
      fun b w _ hw => by simp [hTG_out b w hw]
    have h0s : ∀ b, C83.W9.tildeCoeff sys Φ_star b.1 b.2 y = (κtd_inv y : ℂ) * T_Gtot b y :=
      fun b => (hΦs_tc_eq b y hy).symm
    have h0w : ∀ b, C83.W9.tildeCoeff sys W₁ b.1 b.2 y = G_W b y := fun b => (hGW_eq b y hy.le).symm
    by_cases hy_ts : y ∈ tsupport χtd
    · have hyUc := hχtd_ts_img hy_ts
      have hκ : sys.tildeKappa y = κtd_fn y := by rw [hκ_def y hyUc, hη₁_ts y hy_ts, one_mul]
      have h1w : ∀ a', BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys W₁ b.1 b.2) a' y =
          F_dbar a' y := fun a' => by
        rw [hFd_ts a' y hy hy_ts]
        exact q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S1
          data.D1Tan data.D1Zero D1Tantd D1Zerotd hD1T_sm hD1Z_sm W₁ G_W
          (fun b w hw => hGW_eq b w hw.le) a' hy hy_ts
      have h2w : ∀ a'', BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys W₁ b.1 b.2) a'' y =
          F_vartheta a'' y := fun a'' => by
        rw [hFv_ts a'' y hy hy_ts]
        exact q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S2
          data.D2Tan data.D2Zero D2Tantd D2Zerotd hD2T_sm hD2Z_sm W₁ G_W
          (fun b w hw => hGW_eq b w hw.le) a'' hy hy_ts
      have h1s : ∀ a', BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ_star b.1 b.2) a' y =
          evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a' y := fun a' =>
        q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S1
          data.D1Tan data.D1Zero D1Tantd D1Zerotd hD1T_sm hD1Z_sm Φ_star
          (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) hΦs_tc_eq a' hy hy_ts
      have h2s : ∀ a'', BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ_star b.1 b.2) a'' y =
          evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'' y := fun a'' =>
        q1_eval_match_ts sys χtd η₁ hχtd_ts_img hη₁_ts atd hatd_def data.S2
          data.D2Tan data.D2Zero D2Tantd D2Zerotd hD2T_sm hD2Z_sm Φ_star
          (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) hΦs_tc_eq a'' hy hy_ts
      simp only [h1w, h2w, h1s, h2s, h0s, h0w, hκ, add_mul, Finset.sum_mul]
    · have h1sz : ∀ a', BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ_star b.1 b.2) a' y = 0 ∧
          evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a' y = 0 := fun a' =>
        q1_eval_zero_out sys χtd atd data.S1 data.D1Tan data.D1Zero D1Tantd D1Zerotd Φ_star
          (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) hΦs_tc_eq hTG_out_mul a' hy hy_ts
      have h2sz : ∀ a'', BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ_star b.1 b.2) a'' y = 0 ∧
          evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'' y = 0 := fun a'' =>
        q1_eval_zero_out sys χtd atd data.S2 data.D2Tan data.D2Zero D2Tantd D2Zerotd Φ_star
          (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) hΦs_tc_eq hTG_out_mul a'' hy hy_ts
      have h0sz : ∀ b, (κtd_inv y : ℂ) * T_Gtot b y = 0 := fun b => hTG_out_mul b y hy hy_ts
      have hLs1 : ∀ a', BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys Φ_star b.1 b.2) a' y = 0 := fun a' => (h1sz a').1
      have hRs1 : ∀ a', evalFirstOrderOp S.hn atd data.S1 D1Tantd D1Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a' y = 0 := fun a' => (h1sz a').2
      have hLs2 : ∀ a'', BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys Φ_star b.1 b.2) a'' y = 0 := fun a'' => (h2sz a'').1
      have hRs2 : ∀ a'', evalFirstOrderOp S.hn atd data.S2 D2Tantd D2Zerotd (fun b z => (κtd_inv z : ℂ) * T_Gtot b z) a'' y = 0 := fun a'' => (h2sz a'').2
      simp only [h0s, h0sz, hLs1, hRs1, hLs2, hRs2, mul_zero, zero_mul, map_zero, Finset.sum_const_zero, add_zero]
  exact (congrArg Complex.re hcongr).trans (re_integral_three_finset_sums hi1 hi2 hi0)

private lemma q1_evalFirstOrderOp_congr_halfSpace {n : ℕ} {Iout Iin : Type} [Fintype Iin]
    (hn : 1 ≤ n) (atd : C87.ChartSpace n → ℂ) (S_mat : Matrix Iout Iin ℂ)
    (DT : Fin (2 * n - 1) → C87.ChartSpace n → Matrix Iout Iin ℂ)
    (DZ : C87.ChartSpace n → Matrix Iout Iin ℂ)
    (F G : Iin → C87.ChartSpace n → ℂ)
    (hFG : ∀ b (y : C87.ChartSpace n), y.2 < 0 → F b y = G b y)
    (a : Iout) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    evalFirstOrderOp hn atd S_mat DT DZ F a y = evalFirstOrderOp hn atd S_mat DT DZ G a y := by
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  have hev : ∀ b, F b =ᶠ[𝓝 y] G b := fun b =>
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, fun w hw => hFG b w hw⟩
  have hderiv : ∀ μ b, C87.partialChart μ (F b) y = C87.partialChart μ (G b) y := fun μ b => by
    simp [C87.partialChart, (hev b).fderiv_eq]
  unfold evalFirstOrderOp BoundaryCoords.chartNormDeriv BoundaryCoords.chartTanDeriv
  simp only [hderiv, hFG _ y hy]

private lemma q1_normSqH_sub_eq_of_halfSpace_eq {n : ℕ} {f₁ f₂ g : C87.ChartSpace n → ℂ}
    (hf : ∀ y : C87.ChartSpace n, y.2 < 0 → f₁ y = f₂ y) :
    normSqH (fun y => f₁ y - g y) = normSqH (fun y => f₂ y - g y) := by
  dsimp only [normSqH]
  congr 1
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem (measurableSet_halfSpaceOpen n)] with y hy
  rw [hf y hy]

private noncomputable def q1CommPreConst (n p q : ℕ)
    (κ_min κ_max C_l2_1 C_l2_2 Cd1 Cl1 Cd2 Cl2 : ℝ) : ℝ :=
  let N1 : ℝ := (Fintype.card (FormIdx n p (q + 1)) : ℝ)
  let N2 : ℝ := (Fintype.card (FormIdx n p (q - 1)) : ℝ)
  let τA : ℝ := κ_min / 4
  let τB : ℝ := κ_min / (4 * (N1 + N2 + 1))
  let K1 : ℝ := (4 * τA)⁻¹ * κ_max ^ 2 * N1 * C_l2_1
  let K2 : ℝ := (4 * τA)⁻¹ * κ_max ^ 2 * N2 * C_l2_2
  let M1 : ℝ := (4 * τB)⁻¹ * Cd1 + Cl1
  let M2 : ℝ := (4 * τB)⁻¹ * Cd2 + Cl2
  2 * (K1 + K2 + M1 * (N1 + 1) + M2 * (N2 + 1))

private lemma q1_tanBessel_for_W_forms {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    (W : PQForm n p q) (hW_sm : C83.W9.SmoothOnClosureW9 S.Ω W)
    (hW_bc : ∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (W z)) :
    let Φ := TangentialBesselOp.locFormTanBessel S sys r δ m χ W
    let Φ_star := tanBesselMetricAdjoint S sys r δ m χ Φ
    Φ ∈ C83.W9.DpqW9 S sys.Uc p q ∧
      Φ_star ∈ C83.W9.DpqW9 S sys.Uc p q ∧
      (fun z => (χ₁ z : ℂ) • W z) ∈ C83.W9.DpqW9 S sys.Uc p q ∧
      S.Q1Diag Φ = (S.Q1 Φ Φ).re ∧
      S.Q1 W Φ_star = S.Q1 (fun z => (χ₁ z : ℂ) • W z) Φ_star ∧
      0 ≤ S.Q1Diag W := by
  intro Φ Φ_star
  have hW_bn : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (W z) := fun z hz =>
    (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz.1
      (S.frontier_sub_Nhd hz.1) (sys.Uc_sub_Vr (hU_sub hz.2)) (W z)).mp (hW_bc z hz.1)
  have hΦ_dpq_U : Φ ∈ C83.W9.DpqW9 S U p q :=
    (TangentialBesselOp.tanBesselReg_bounds S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm).2.2
      hδ hW_sm hq1 hqn hW_bn
  have hΦ_dpq : Φ ∈ C83.W9.DpqW9 S sys.Uc p q := C83.W9.DpqW9.mono hU_sub hΦ_dpq_U
  rcases hΦ_dpq_U with ⟨_, _, hΦ_sm, _, hΦ_bn⟩
  have hΦs_dpq_U : Φ_star ∈ C83.W9.DpqW9 S U p q :=
    tanBesselMetricAdjoint_mem_dpq S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hΦ_sm hq1 hqn hΦ_bn
  have hΦs_dpq : Φ_star ∈ C83.W9.DpqW9 S sys.Uc p q := C83.W9.DpqW9.mono hU_sub hΦs_dpq_U
  rcases hΦs_dpq_U with ⟨_, _, hΦs_sm, _, hΦs_bn⟩
  have hW₁_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • W z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd hW_sm
  have hW₁_van : C83.W9.VanishesOutsideCompactInClosure S.Ω U (fun z => (χ₁ z : ℂ) • W z) :=
    ⟨tsupport χ₁ ∩ closure S.Ω, hχ₁_cs.isCompact.inter_right isClosed_closure,
      Set.inter_subset_inter_left _ hχ₁_sub, fun z hz hnot => by
        have hnot1 : z ∉ tsupport χ₁ := fun h => hnot ⟨h, hz⟩
        simp [image_eq_zero_of_notMem_tsupport hnot1]⟩
  have hW₁_bn : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z ((fun z => (χ₁ z : ℂ) • W z) z) :=
    fun z hz => vanishesNormalAt_smul (χ₁ z : ℂ) (hW_bn z hz)
  have hW₁_dpq_U : (fun z => (χ₁ z : ℂ) • W z) ∈ C83.W9.DpqW9 S U p q :=
    ⟨hq1, hqn, hW₁_sm, hW₁_van, hW₁_bn⟩
  have hW₁_dpq : (fun z => (χ₁ z : ℂ) • W z) ∈ C83.W9.DpqW9 S sys.Uc p q :=
    C83.W9.DpqW9.mono hU_sub hW₁_dpq_U
  have hΦ_van_all : ∀ z : Cn n, z ∉ tsupport χ → Φ z = 0 := fun z hz => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc
    · simp only [hx, ↓reduceIte, hχ0, Complex.ofReal_zero, zero_mul]
    · simp only [hx, ↓reduceIte]
  have hΦs_van_all : ∀ z : Cn n, z ∉ tsupport χ → Φ_star z = 0 := fun z hz => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc
    · simp only [hx, ↓reduceIte, hχ0, Complex.ofReal_zero, zero_div, zero_mul]
    · simp only [hx, ↓reduceIte]
  have hΦ_vni : ∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (Φ z) := fun z hzfr => by
    by_cases hzU : z ∈ U
    · exact (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hzfr
        (S.frontier_sub_Nhd hzfr) (sys.Uc_sub_Vr (hU_sub hzU)) (Φ z)).mpr (hΦ_bn z ⟨hzfr, hzU⟩)
    · rw [hΦ_van_all z (fun h => hzU (hχ_sub h))]; exact vanishesNormalIntrinsic_zero z
  have hΦs_vni : ∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (Φ_star z) := fun z hzfr => by
    by_cases hzU : z ∈ U
    · exact (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hzfr
        (S.frontier_sub_Nhd hzfr) (sys.Uc_sub_Vr (hU_sub hzU)) (Φ_star z)).mpr (hΦs_bn z ⟨hzfr, hzU⟩)
    · rw [hΦs_van_all z (fun h => hzU (hχ_sub h))]; exact vanishesNormalIntrinsic_zero z
  have hW₁_vni : ∀ z ∈ frontier S.Ω,
      BoundaryCoords.VanishesNormalIntrinsic S z ((χ₁ z : ℂ) • W z) := fun z hzfr => by
    by_cases hzU : z ∈ U
    · exact (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hzfr
        (S.frontier_sub_Nhd hzfr) (sys.Uc_sub_Vr (hU_sub hzU)) ((χ₁ z : ℂ) • W z)).mpr (hW₁_bn z ⟨hzfr, hzU⟩)
    · have hW₁0 : ((χ₁ z : ℂ) • W z) = 0 := by
        simp [image_eq_zero_of_notMem_tsupport fun h => hzU (hχ₁_sub h)]
      rw [hW₁0]; exact vanishesNormalIntrinsic_zero z
  obtain ⟨hW_dom, hW_wd, hW_ds⟩ := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hW_sm hW_bc
  obtain ⟨hW₁_dom, hW₁_wd, hW₁_ds⟩ := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hW₁_sm hW₁_vni
  obtain ⟨hΦ_dom, _, _⟩ := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hΦ_sm hΦ_vni
  obtain ⟨hΦs_dom, hΦs_wd, hΦs_ds⟩ := BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hΦs_sm hΦs_vni
  refine ⟨hΦ_dpq, hΦs_dpq, hW₁_dpq, q1Diag_eq_q1_re_of_domQ S hq1 hΦ_dom,
    q1_eq_of_cut S hχ_cd hχ_eq hW_sm hW₁_sm hW_wd hW_ds hW₁_wd hW₁_ds hΦs_wd hΦs_ds
      hW_dom hW₁_dom hΦs_dom hΦs_van_all,
    add_nonneg (add_nonneg (S.l2NormSq_nonneg _) (S.l2NormSq_nonneg _)) (S.l2NormSq_nonneg _)⟩

private structure Q1CutOps {n : ℕ} (p q : ℕ) (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (χ : Cn n → ℝ) where
  data : BoundaryCoords.ChartDiffData n p q
  hchart_dbar_theta : ∀ (u : PQForm n p q), C83.W9.SmoothOnClosureW9 S.Ω u →
    C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u →
      ∀ y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω),
        (∀ (a : FormIdx n p (q + 1)),
            C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y =
              BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y) ∧
          ∀ (a : FormIdx n p (q - 1)),
            C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y =
              BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y
  hq1_chart : ∀ (u ϕ : PQForm n p q), u ∈ C83.W9.DpqW9 S sys.Uc p q → ϕ ∈ C83.W9.DpqW9 S sys.Uc p q →
    S.Q1 u ϕ = ∫ y in C83.W9.HalfSpaceOpen n,
      (∑ a : FormIdx n p (q + 1), BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
          starRingEnd ℂ (BoundaryCoords.evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) +
        ∑ a : FormIdx n p (q - 1), BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
          starRingEnd ℂ (BoundaryCoords.evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) +
        ∑ b : FormIdx n p q, C83.W9.tildeCoeff sys u b.1 b.2 y * starRingEnd ℂ (C83.W9.tildeCoeff sys ϕ b.1 b.2 y)) *
        (sys.tildeKappa y : ℂ)
  χtd : C87.ChartSpace n → ℝ
  hχtd_cd : ContDiff ℝ ∞ χtd
  hχtd_cs : HasCompactSupport χtd
  hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y)
  hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0
  hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ))
  hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ))
  hχtd_ts_Ky : tsupport χtd ⊆ sys.Ψ '' tsupport χ
  hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc
  η₁ : C87.ChartSpace n → ℝ
  hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1
  κtd_fn : C87.ChartSpace n → ℝ
  κtd_inv : C87.ChartSpace n → ℝ
  hκi_cd : ContDiff ℝ ∞ κtd_inv
  hκi_cs : HasCompactSupport κtd_inv
  hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ))
  hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ))
  hκ_nn : ∀ y, 0 ≤ κtd_fn y
  hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y
  hκi_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_inv y = η₁ y * (sys.tildeKappa y)⁻¹
  hκ_inv_eq : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1
  κ_min : ℝ
  κ_max : ℝ
  hκmin0 : 0 < κ_min
  hκmax0 : 0 ≤ κ_max
  hκ_lo : ∀ y ∈ tsupport χtd, κ_min ≤ κtd_fn y
  hκ_bdd : ∀ y, |κtd_fn y| ≤ κ_max
  atd : C87.ChartSpace n → ℂ
  hatd_cd : ContDiff ℝ ∞ atd
  hatd_cs : HasCompactSupport atd
  hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ)
  D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ
  D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ
  D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ
  D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ
  hD1T_cd : ∀ i a' b, ContDiff ℝ ∞ (fun y => D1Tantd i y a' b)
  hD1T_cs : ∀ i a' b, HasCompactSupport (fun y => D1Tantd i y a' b)
  hD1Z_cd : ∀ a' b, ContDiff ℝ ∞ (fun y => D1Zerotd y a' b)
  hD1Z_cs : ∀ a' b, HasCompactSupport (fun y => D1Zerotd y a' b)
  hD2T_cd : ∀ i a'' b, ContDiff ℝ ∞ (fun y => D2Tantd i y a'' b)
  hD2T_cs : ∀ i a'' b, HasCompactSupport (fun y => D2Tantd i y a'' b)
  hD2Z_cd : ∀ a'' b, ContDiff ℝ ∞ (fun y => D2Zerotd y a'' b)
  hD2Z_cs : ∀ a'' b, HasCompactSupport (fun y => D2Zerotd y a'' b)
  hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y
  hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y
  hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y
  hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y

private structure Q1CommBounds {n p q : ℕ} {S : C83.W9.Setting n}
    {sys : C83.W9.AdmissibleSystem S} {χ : Cn n → ℝ}
    (ops : Q1CutOps p q S sys χ) (ε r_prev r : ℝ) (m : ℕ) where
  C_l2_1 : ℝ
  C_l2_2 : ℝ
  Cd1 : ℝ
  Cl1 : ℝ
  Cd2 : ℝ
  Cl2 : ℝ
  hCd1 : 0 ≤ Cd1
  hCl1 : 0 ≤ Cl1
  hCd2 : 0 ≤ Cd2
  hCl2 : 0 ≤ Cl2
  h_l2_1 : ∀ {δ : ℝ}, 0 < δ →
    ∀ (G_W : FormIdx n p q → C87.ChartSpace n → ℂ)
      (D1_fun : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
      (D2_fun : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ),
      (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
      (∀ a', SliceCCInfOnHalfSpace (D1_fun a') ∧
        MemLp (D1_fun a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        ∀ y, y.2 < 0 → y ∈ tsupport ops.χtd →
          D1_fun a' y = evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd G_W a' y) →
      (∀ a'', SliceCCInfOnHalfSpace (D2_fun a'') ∧
        MemLp (D2_fun a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        ∀ y, y.2 < 0 → y ∈ tsupport ops.χtd →
          D2_fun a'' y = evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd G_W a'' y) →
      ∀ a' : FormIdx n p (q + 1),
        normSqH (fun y =>
            evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd
              (fun b => T_tan r δ m ops.χtd (G_W b)) a' y -
            T_tan r δ m ops.χtd (evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd G_W a') y) ≤
          C_l2_1 * (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
               ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun a')) +
               ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun a'')))
  h_l2_2 : ∀ {δ : ℝ}, 0 < δ →
    ∀ (G_W : FormIdx n p q → C87.ChartSpace n → ℂ)
      (D1_fun : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
      (D2_fun : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ),
      (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
      (∀ a', SliceCCInfOnHalfSpace (D1_fun a') ∧
        MemLp (D1_fun a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        ∀ y, y.2 < 0 → y ∈ tsupport ops.χtd →
          D1_fun a' y = evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd G_W a' y) →
      (∀ a'', SliceCCInfOnHalfSpace (D2_fun a'') ∧
        MemLp (D2_fun a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        ∀ y, y.2 < 0 → y ∈ tsupport ops.χtd →
          D2_fun a'' y = evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd G_W a'' y) →
      ∀ a'' : FormIdx n p (q - 1),
        normSqH (fun y =>
            evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd
              (fun b => T_tan r δ m ops.χtd (G_W b)) a'' y -
            T_tan r δ m ops.χtd (evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd G_W a'') y) ≤
          C_l2_2 * (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) +
               ∑ a' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D1_fun a')) +
               ∑ a'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (D2_fun a'')))
  h_adj_1 : ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
    ∀ (F : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ)
      (G_Φ G_W G_tot_sch T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ),
      (∀ a', SliceCCInfOnHalfSpace (F a') ∧ MemLp (F a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
      (∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b)) →
      (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
      (∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b)) →
      (∀ b, ContDiff ℝ ∞ (T_Gtot b) ∧ HasCompactSupport (T_Gtot b)) →
      (∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m ops.χtd (G_W b) y) →
      (∀ b y, y.2 < 0 → G_tot_sch b y = (ops.κtd_fn y : ℂ) * G_Φ b y) →
      (∀ b y, y.2 < 0 → T_Gtot b y = T_tan r δ m ops.χtd (G_tot_sch b) y) →
      (∀ b y, y ∉ tsupport ops.χtd → T_Gtot b y = 0) →
      ∀ a' : FormIdx n p (q + 1),
        |(∫ y in C83.W9.HalfSpaceOpen n, F a' y * starRingEnd ℂ
            ((ops.κtd_fn y : ℂ) * evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd
                (fun b z => (ops.κtd_inv z : ℂ) * T_Gtot b z) a' y -
              T_tan r δ m ops.χtd (fun w => (ops.κtd_fn w : ℂ) *
                evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd G_Φ a' w) y) ∂volume).re| ≤
          τ * (∑ c' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd G_Φ c') +
                ∑ c'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd G_Φ c'')) +
            ((4 * τ)⁻¹ * Cd1 + Cl1) *
              (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a')) +
                ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)))
  h_adj_2 : ∀ {δ : ℝ}, 0 < δ → ∀ {τ : ℝ}, 0 < τ →
    ∀ (F : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ)
      (G_Φ G_W G_tot_sch T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ),
      (∀ a'', SliceCCInfOnHalfSpace (F a'') ∧ MemLp (F a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
      (∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b)) →
      (∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)) →
      (∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b)) →
      (∀ b, ContDiff ℝ ∞ (T_Gtot b) ∧ HasCompactSupport (T_Gtot b)) →
      (∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m ops.χtd (G_W b) y) →
      (∀ b y, y.2 < 0 → G_tot_sch b y = (ops.κtd_fn y : ℂ) * G_Φ b y) →
      (∀ b y, y.2 < 0 → T_Gtot b y = T_tan r δ m ops.χtd (G_tot_sch b) y) →
      (∀ b y, y ∉ tsupport ops.χtd → T_Gtot b y = 0) →
      ∀ a'' : FormIdx n p (q - 1),
        |(∫ y in C83.W9.HalfSpaceOpen n, F a'' y * starRingEnd ℂ
            ((ops.κtd_fn y : ℂ) * evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd
                (fun b z => (ops.κtd_inv z : ℂ) * T_Gtot b z) a'' y -
              T_tan r δ m ops.χtd (fun w => (ops.κtd_fn w : ℂ) *
                evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd G_Φ a'' w) y) ∂volume).re| ≤
          τ * (∑ c' : FormIdx n p (q + 1), normSqH (evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd G_Φ c') +
                ∑ c'' : FormIdx n p (q - 1), normSqH (evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd G_Φ c'')) +
            ((4 * τ)⁻¹ * Cd2 + Cl2) *
              (normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F a'')) +
                ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)))

private structure Q1WSchwartz {n p q : ℕ} {S : C83.W9.Setting n}
    {sys : C83.W9.AdmissibleSystem S} {χ : Cn n → ℝ}
    (ops : Q1CutOps p q S sys χ) (χ₁ : Cn n → ℝ) (r δ : ℝ) (m : ℕ)
    (W Φ Φ_star : PQForm n p q) where
  G_W : FormIdx n p q → C87.ChartSpace n → ℂ
  G_Φ : FormIdx n p q → C87.ChartSpace n → ℂ
  G_tot_sch : FormIdx n p q → C87.ChartSpace n → ℂ
  T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ
  F_dbar : FormIdx n p (q + 1) → C87.ChartSpace n → ℂ
  F_vartheta : FormIdx n p (q - 1) → C87.ChartSpace n → ℂ
  hGW : ∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b)
  hGW_eq : ∀ b y, y.2 ≤ 0 → G_W b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) b.1 b.2 y
  hGΦ : ∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b)
  hGΦ_eq_T : ∀ b y, y.2 < 0 → G_Φ b y = T_tan r δ m ops.χtd (G_W b) y
  hGΦ_out_prop : ∀ b y, y ∉ tsupport ops.χtd → G_Φ b y = 0
  hGt : ∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b)
  hGt_eq : ∀ b y, y.2 < 0 → G_tot_sch b y = (ops.κtd_fn y : ℂ) * G_Φ b y
  hT : ∀ b, ContDiff ℝ ∞ (T_Gtot b) ∧ HasCompactSupport (T_Gtot b)
  hTG_eq : ∀ b y, y.2 < 0 → T_Gtot b y = T_tan r δ m ops.χtd (G_tot_sch b) y
  hTG_out : ∀ b y, y ∉ tsupport ops.χtd → T_Gtot b y = 0
  hTG_cd_cs : ∀ b, ContDiff ℝ ∞ (fun z => (ops.κtd_inv z : ℂ) * T_Gtot b z) ∧
    HasCompactSupport (fun z => (ops.κtd_inv z : ℂ) * T_Gtot b z)
  hFd : ∀ a', SliceCCInfOnHalfSpace (F_dbar a') ∧ MemLp (F_dbar a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))
  hFv : ∀ a'', SliceCCInfOnHalfSpace (F_vartheta a'') ∧ MemLp (F_vartheta a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))
  hFd_eq : ∀ a' y, y.2 ≤ 0 → F_dbar a' y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a'.1 a'.2 y
  hFv_eq : ∀ a'' y, y.2 ≤ 0 → F_vartheta a'' y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a''.1 a''.2 y
  hΦ_tc_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → G_Φ b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y
  hΦs_tc_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → (ops.κtd_inv y : ℂ) * T_Gtot b y = C83.W9.tildeCoeff sys Φ_star b.1 b.2 y
  hFd_eq_eval1_ts : ∀ a' y, y.2 < 0 → y ∈ tsupport ops.χtd →
    F_dbar a' y = evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd G_W a' y
  hFv_eq_eval2_ts : ∀ a'' y, y.2 < 0 → y ∈ tsupport ops.χtd →
    F_vartheta a'' y = evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd G_W a'' y
  hDΦs1_mem : ∀ a', MemLp (evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd
    (fun b z => (ops.κtd_inv z : ℂ) * T_Gtot b z) a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))
  hDΦs2_mem : ∀ a'', MemLp (evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd
    (fun b z => (ops.κtd_inv z : ℂ) * T_Gtot b z) a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n))

private lemma q1_tanBessel_for_W_ineq {n p q : ℕ} {S : C83.W9.Setting n}
    {sys : C83.W9.AdmissibleSystem S} {χ : Cn n → ℝ}
    (ops : Q1CutOps p q S sys χ) (χ₁ : Cn n → ℝ)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (bnds : Q1CommBounds ops ε r_prev r m)
    {δ : ℝ} (hδ : 0 < δ)
    (W Φ Φ_star : PQForm n p q)
    (hΦ_dpq : Φ ∈ C83.W9.DpqW9 S sys.Uc p q) (hΦs_dpq : Φ_star ∈ C83.W9.DpqW9 S sys.Uc p q)
    (hW₁_dpq : (fun z => (χ₁ z : ℂ) • W z) ∈ C83.W9.DpqW9 S sys.Uc p q)
    (hQ1Diag_Φ : S.Q1Diag Φ = (S.Q1 Φ Φ).re)
    (hQ1_W_eq : S.Q1 W Φ_star = S.Q1 (fun z => (χ₁ z : ℂ) • W z) Φ_star)
    (hQ1Diag_W_nn : 0 ≤ S.Q1Diag W)
    (wd : Q1WSchwartz ops χ₁ r δ m W Φ Φ_star) :
    let C_pre := q1CommPreConst n p q ops.κ_min ops.κ_max bnds.C_l2_1 bnds.C_l2_2 bnds.Cd1 bnds.Cl1 bnds.Cd2 bnds.Cl2
    S.Q1Diag Φ ≤
      2 * (S.Q1 W Φ_star).re +
        max C_pre 1 *
          ((∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
              ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
                (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) a.1 a.2) y‖ₑ ^ 2).toReal +
           (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q + 1),
              ‖TangentialBesselOp.tanBesselL2 r_prev δ m
                (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a.1 a.2) y‖ₑ ^ 2).toReal +
           (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q - 1),
              ‖TangentialBesselOp.tanBesselL2 r_prev δ m
                (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a.1 a.2) y‖ₑ ^ 2).toReal +
           S.Q1Diag W) := by
  intro C_pre
  have hFd_eq_DW1 : ∀ a' w, w.2 < 0 →
      (ops.χtd w : ℂ) * wd.F_dbar a' w =
        (ops.χtd w : ℂ) * evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd wd.G_W a' w :=
    fun a' w hw => by
      by_cases hw_ts : w ∈ tsupport ops.χtd
      · rw [wd.hFd_eq_eval1_ts a' w hw hw_ts]
      · simp [image_eq_zero_of_notMem_tsupport hw_ts]
  have hFv_eq_DW2 : ∀ a'' w, w.2 < 0 →
      (ops.χtd w : ℂ) * wd.F_vartheta a'' w =
        (ops.χtd w : ℂ) * evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd wd.G_W a'' w :=
    fun a'' w hw => by
      by_cases hw_ts : w ∈ tsupport ops.χtd
      · rw [wd.hFv_eq_eval2_ts a'' w hw hw_ts]
      · simp [image_eq_zero_of_notMem_tsupport hw_ts]
  have h_core := q1_commutator_chart_core S r_prev r ε m hre_le hr_lo hr_hi hε0 hε1 hδ
    ops.χtd ops.κtd_fn ops.κtd_inv ops.hχtd_cd ops.hχtd_cs ops.hκC_cd ops.hκC_cs ops.hκ_nn
    ops.κ_min ops.κ_max ops.hκmin0 ops.hκmax0 ops.hκ_lo ops.hκ_bdd ops.hκ_inv_eq
    ops.atd ops.hatd_cd ops.hatd_cs ops.data ops.D1Tantd ops.D1Zerotd
    ops.hD1T_cd ops.hD1T_cs ops.hD1Z_cd ops.hD1Z_cs
    ops.D2Tantd ops.D2Zerotd ops.hD2T_cd ops.hD2T_cs ops.hD2Z_cd ops.hD2Z_cs
    wd.G_W wd.G_Φ wd.G_tot_sch wd.T_Gtot wd.F_dbar wd.F_vartheta
    wd.hGW wd.hGΦ wd.hGt wd.hFd wd.hFv
    wd.hGΦ_eq_T (fun b y _ hy => wd.hGΦ_out_prop b y hy) wd.hGt_eq wd.hTG_eq wd.hTG_out
    hFd_eq_DW1 hFv_eq_DW2 wd.hDΦs1_mem wd.hDΦs2_mem
    bnds.C_l2_1 bnds.C_l2_2 bnds.Cd1 bnds.Cl1 bnds.Cd2 bnds.Cl2 bnds.hCd1 bnds.hCl1 bnds.hCd2 bnds.hCl2
    (fun a' => (le_of_eq (q1_normSqH_sub_eq_of_halfSpace_eq fun y hy =>
      q1_evalFirstOrderOp_congr_halfSpace S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd wd.G_Φ
        (fun b => T_tan r δ m ops.χtd (wd.G_W b)) wd.hGΦ_eq_T a' hy)).trans
      (bnds.h_l2_1 hδ wd.G_W wd.F_dbar wd.F_vartheta wd.hGW
        (fun c' => ⟨(wd.hFd c').1, (wd.hFd c').2, wd.hFd_eq_eval1_ts c'⟩)
        (fun c'' => ⟨(wd.hFv c'').1, (wd.hFv c'').2, wd.hFv_eq_eval2_ts c''⟩) a'))
    (fun a'' => (le_of_eq (q1_normSqH_sub_eq_of_halfSpace_eq fun y hy =>
      q1_evalFirstOrderOp_congr_halfSpace S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd wd.G_Φ
        (fun b => T_tan r δ m ops.χtd (wd.G_W b)) wd.hGΦ_eq_T a'' hy)).trans
      (bnds.h_l2_2 hδ wd.G_W wd.F_dbar wd.F_vartheta wd.hGW
        (fun c' => ⟨(wd.hFd c').1, (wd.hFd c').2, wd.hFd_eq_eval1_ts c'⟩)
        (fun c'' => ⟨(wd.hFv c'').1, (wd.hFv c'').2, wd.hFv_eq_eval2_ts c''⟩) a''))
    (fun {τ} hτ a' => bnds.h_adj_1 hδ hτ wd.F_dbar wd.G_Φ wd.G_W wd.G_tot_sch wd.T_Gtot
      wd.hFd wd.hGΦ wd.hGW wd.hGt wd.hT wd.hGΦ_eq_T wd.hGt_eq wd.hTG_eq wd.hTG_out a')
    (fun {τ} hτ a'' => bnds.h_adj_2 hδ hτ wd.F_vartheta wd.G_Φ wd.G_W wd.G_tot_sch wd.T_Gtot
      wd.hFv wd.hGΦ wd.hGW wd.hGt wd.hT wd.hGΦ_eq_T wd.hGt_eq wd.hTG_eq wd.hTG_out a'')
  have hQ1_Φ_eq := q1_tanBessel_Q1_Φ_eq sys ops.χtd ops.η₁ ops.κtd_fn ops.hκC_cd ops.hκC_cs ops.hχtd_ts_img
    ops.hη₁_ts ops.hκ_def ops.atd ops.hatd_cd ops.hatd_cs ops.hatd_def ops.data ops.D1Tantd ops.D1Zerotd
    ops.hD1T_cd ops.hD1T_cs ops.hD1Z_cd ops.hD1Z_cs
    ops.D2Tantd ops.D2Zerotd ops.hD2T_cd ops.hD2T_cs ops.hD2Z_cd ops.hD2Z_cs
    ops.hD1T_sm ops.hD1Z_sm ops.hD2T_sm ops.hD2Z_sm Φ hΦ_dpq ops.hq1_chart wd.G_Φ wd.hGΦ wd.hΦ_tc_eq wd.hGΦ_out_prop
  have hQ1_WΦs_eq := q1_tanBessel_Q1_WΦs_eq sys ops.χtd ops.η₁ ops.κtd_fn ops.κtd_inv ops.hκC_cd ops.hκC_cs
    ops.hχtd_ts_img ops.hη₁_ts ops.hκ_def ops.atd ops.hatd_def ops.data ops.D1Tantd ops.D1Zerotd ops.D2Tantd ops.D2Zerotd
    ops.hD1T_sm ops.hD1Z_sm ops.hD2T_sm ops.hD2Z_sm (fun z => (χ₁ z : ℂ) • W z) Φ_star hW₁_dpq hΦs_dpq
    ops.hq1_chart wd.G_W wd.T_Gtot wd.F_dbar wd.F_vartheta wd.hGW wd.hGW_eq wd.hTG_cd_cs wd.hTG_out wd.hΦs_tc_eq
    (fun a' => (wd.hFd a').2) (fun a'' => (wd.hFv a'').2) wd.hFd_eq_eval1_ts wd.hFv_eq_eval2_ts
    wd.hDΦs1_mem wd.hDΦs2_mem
  have hGW_sl : ∀ b, SliceCCInfOnHalfSpace (wd.G_W b) ∧
      MemLp (wd.G_W b) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun b => ⟨sliceCCInf_of_contDiff_hasCompactSupport (wd.hGW b).1 (wd.hGW b).2,
      ((wd.hGW b).1.continuous.memLp_of_hasCompactSupport (wd.hGW b).2 : MemLp _ 2 volume).restrict _⟩
  have hSW_lint := q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p q) (r_prev + ε) δ m hδ hre_le
    (fun b : FormIdx n p q => C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) b.1 b.2) wd.G_W hGW_sl wd.hGW_eq
  have hSD_lint := q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p (q + 1)) r_prev δ m hδ hrp_le
    (fun a' : FormIdx n p (q + 1) => C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a'.1 a'.2)
    wd.F_dbar wd.hFd wd.hFd_eq
  have hSV_lint := q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p (q - 1)) r_prev δ m hδ hrp_le
    (fun a'' : FormIdx n p (q - 1) => C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a''.1 a''.2)
    wd.F_vartheta wd.hFv wd.hFv_eq
  have hCpre_le : C_pre ≤ max C_pre 1 := le_max_left _ _
  have hRHS_nn : 0 ≤ (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (wd.G_W b)) +
      ∑ c' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (wd.F_dbar c')) +
      ∑ c'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (wd.F_vartheta c''))) :=
    add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
      (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)) (Finset.sum_nonneg fun _ _ => normSqH_nonneg _)
  have hLHS := hQ1Diag_Φ.trans hQ1_Φ_eq
  have hW_re := (congrArg Complex.re hQ1_W_eq).trans hQ1_WΦs_eq
  have h_sum3 :
      ((∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
          ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
            (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) a.1 a.2) y‖ₑ ^ 2).toReal +
        (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q + 1),
          ‖TangentialBesselOp.tanBesselL2 r_prev δ m
            (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a.1 a.2) y‖ₑ ^ 2).toReal +
        (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q - 1),
          ‖TangentialBesselOp.tanBesselL2 r_prev δ m
            (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a.1 a.2) y‖ₑ ^ 2).toReal) =
      (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (wd.G_W b)) +
        ∑ c' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (wd.F_dbar c')) +
        ∑ c'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (wd.F_vartheta c''))) :=
    congrArg₂ (· + ·) (congrArg₂ (· + ·) hSW_lint hSD_lint) hSV_lint
  have hC_step1 :
      C_pre *
        (∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (wd.G_W b)) +
          ∑ c' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (wd.F_dbar c')) +
          ∑ c'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (wd.F_vartheta c''))) ≤
      max C_pre 1 *
        ((∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (wd.G_W b)) +
          ∑ c' : FormIdx n p (q + 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (wd.F_dbar c')) +
          ∑ c'' : FormIdx n p (q - 1), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (wd.F_vartheta c''))) +
          S.Q1Diag W) :=
    (mul_le_mul_of_nonneg_right hCpre_le hRHS_nn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hQ1Diag_W_nn) (le_trans zero_le_one (le_max_right _ _)))
  have hC_step := hC_step1.trans_eq (congrArg (fun x => max C_pre 1 * (x + S.Q1Diag W)) h_sum3.symm)
  exact (le_of_eq hLHS).trans (h_core.trans (add_le_add (le_of_eq (congrArg (2 * ·) hW_re.symm)) hC_step))

private lemma q1_tanBessel_commutator_for_W {n p q : ℕ} {S : C83.W9.Setting n}
    {sys : C83.W9.AdmissibleSystem S} (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (ops : Q1CutOps p q S sys χ) (χ₁ : Cn n → ℝ)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ)) (hm0 : r ≤ (2 * m : ℝ))
    (bnds : Q1CommBounds ops ε r_prev r m)
    {δ : ℝ} (hδ : 0 < δ)
    (W : PQForm n p q)
    (hW_sm : C83.W9.SmoothOnClosureW9 S.Ω W)
    (hW_bc : ∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (W z)) :
    let Φ := TangentialBesselOp.locFormTanBessel S sys r δ m χ W
    let Φ_star := tanBesselMetricAdjoint S sys r δ m χ Φ
    let C_pre := q1CommPreConst n p q ops.κ_min ops.κ_max bnds.C_l2_1 bnds.C_l2_2 bnds.Cd1 bnds.Cl1 bnds.Cd2 bnds.Cl2
    S.Q1Diag Φ ≤
      2 * (S.Q1 W Φ_star).re +
        max C_pre 1 *
          ((∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
              ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
                (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) a.1 a.2) y‖ₑ ^ 2).toReal +
           (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q + 1),
              ‖TangentialBesselOp.tanBesselL2 r_prev δ m
                (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a.1 a.2) y‖ₑ ^ 2).toReal +
           (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q - 1),
              ‖TangentialBesselOp.tanBesselL2 r_prev δ m
                (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a.1 a.2) y‖ₑ ^ 2).toReal +
           S.Q1Diag W) := by
  classical
  intro Φ Φ_star _
  obtain ⟨hΦ_dpq, hΦs_dpq, hW₁_dpq, hQ1Diag_Φ, hQ1_W_eq, hQ1Diag_W_nn⟩ :=
    q1_tanBessel_for_W_forms S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq
      r hδ m hm W hW_sm hW_bc
  let W₁ : PQForm n p q := fun z => (χ₁ z : ℂ) • W z
  have hW₁_sm : C83.W9.SmoothOnClosureW9 S.Ω W₁ := smoothOnClosureW9_smul_real S hχ₁_cd hW_sm
  have hW₁_van_ts : ∀ z : Cn n, z ∉ tsupport χ₁ → W₁ z = 0 := fun z hz => by
    simp [W₁, image_eq_zero_of_notMem_tsupport hz]
  have hdbarW_cut_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • S.dbar W z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd (smoothOnClosureW9_dbar S hW_sm)
  have hvarthetaW_cut_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • S.vartheta W z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd (smoothOnClosureW9_vartheta S hW_sm)
  have hdbarW_cut_van : ∀ z : Cn n, z ∉ tsupport χ₁ → ((χ₁ z : ℂ) • S.dbar W z) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hvarthetaW_cut_van : ∀ z : Cn n, z ∉ tsupport χ₁ → ((χ₁ z : ℂ) • S.vartheta W z) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hGW_ex := fun b : FormIdx n p q => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hW₁_sm hW₁_van_ts b.1 b.2
  choose G_W hGW_cd hGW_cs hGW_eq using hGW_ex
  have hGW : ∀ b, ContDiff ℝ ∞ (G_W b) ∧ HasCompactSupport (G_W b) := fun b => ⟨hGW_cd b, hGW_cs b⟩
  have hGΦ_ex := fun b : FormIdx n p q => q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0
    ops.hχtd_cd ops.hχtd_cs (hGW_cd b) (hGW_cs b)
  choose G_Φ hGΦ_cd hGΦ_cs hGΦ_eq_T hGΦ_out_prop using hGΦ_ex
  have hGΦ : ∀ b, ContDiff ℝ ∞ (G_Φ b) ∧ HasCompactSupport (G_Φ b) := fun b => ⟨hGΦ_cd b, hGΦ_cs b⟩
  let G_tot_sch : FormIdx n p q → C87.ChartSpace n → ℂ := fun b y => (ops.κtd_fn y : ℂ) * G_Φ b y
  have hGt : ∀ b, ContDiff ℝ ∞ (G_tot_sch b) ∧ HasCompactSupport (G_tot_sch b) := fun b =>
    ⟨ops.hκC_cd.mul (hGΦ_cd b), ops.hκC_cs.mul_right⟩
  have hT_ex := fun b : FormIdx n p q => q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0
    ops.hχtd_cd ops.hχtd_cs (hGt b).1 (hGt b).2
  choose T_Gtot hTG_cd hTG_cs hTG_eq hTG_out using hT_ex
  have hT : ∀ b, ContDiff ℝ ∞ (T_Gtot b) ∧ HasCompactSupport (T_Gtot b) := fun b => ⟨hTG_cd b, hTG_cs b⟩
  have hFd_ex := fun a' : FormIdx n p (q + 1) => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hdbarW_cut_sm hdbarW_cut_van a'.1 a'.2
  choose F_dbar hFd_cd hFd_cs hFd_eq using hFd_ex
  have hFv_ex := fun a'' : FormIdx n p (q - 1) => q1_tildeCoeff_compact_schwartz_lift sys hU_sub
    hχ₁_cs.isCompact hχ₁_sub hvarthetaW_cut_sm hvarthetaW_cut_van a''.1 a''.2
  choose F_vartheta hFv_cd hFv_cs hFv_eq using hFv_ex
  have hFd : ∀ a', SliceCCInfOnHalfSpace (F_dbar a') ∧ MemLp (F_dbar a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun a' => ⟨sliceCCInf_of_contDiff_hasCompactSupport (hFd_cd a') (hFd_cs a'),
      ((hFd_cd a').continuous.memLp_of_hasCompactSupport (hFd_cs a') : MemLp _ 2 volume).restrict _⟩
  have hFv : ∀ a'', SliceCCInfOnHalfSpace (F_vartheta a'') ∧ MemLp (F_vartheta a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun a'' => ⟨sliceCCInf_of_contDiff_hasCompactSupport (hFv_cd a'') (hFv_cs a''),
      ((hFv_cd a'').continuous.memLp_of_hasCompactSupport (hFv_cs a'') : MemLp _ 2 volume).restrict _⟩
  obtain ⟨hΦ_tc_eq, hΦs_tc_eq⟩ := q1_tanBessel_chart_coeffs_match sys r δ m hδ hm0
    χ χ₁ hχ_eq ops.χtd ops.η₁ ops.κtd_fn ops.κtd_inv ops.hχtd_in ops.hχtd_out ops.hχC_cd ops.hχC_cs ops.hχtd_ts_img
    ops.hη₁_ts ops.hκ_def ops.hκi_def W G_W G_Φ G_tot_sch T_Gtot hGW_cd hGW_eq hGΦ_eq_T (fun b => (hGt b).1)
    (fun _ _ _ => rfl) hTG_eq hTG_out
  have hTG_cd_cs : ∀ b, ContDiff ℝ ∞ (fun z => (ops.κtd_inv z : ℂ) * T_Gtot b z) ∧
      HasCompactSupport (fun z => (ops.κtd_inv z : ℂ) * T_Gtot b z) := fun b =>
    ⟨(Complex.ofRealCLM.contDiff.comp ops.hκi_cd).mul (hTG_cd b),
      (ops.hκi_cs.comp_left Complex.ofReal_zero).mul_right⟩
  have hD1Φs_p := fun a' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn ops.atd ops.hatd_cd ops.hatd_cs
    ops.data.S1 ops.D1Tantd ops.D1Zerotd ops.hD1T_cd ops.hD1T_cs ops.hD1Z_cd ops.hD1Z_cs _ hTG_cd_cs a'
  have hD2Φs_p := fun a'' => evalFirstOrderOp_contDiff_hasCompactSupport S.hn ops.atd ops.hatd_cd ops.hatd_cs
    ops.data.S2 ops.D2Tantd ops.D2Zerotd ops.hD2T_cd ops.hD2T_cs ops.hD2Z_cd ops.hD2Z_cs _ hTG_cd_cs a''
  have hDΦs1_mem : ∀ a', MemLp (evalFirstOrderOp S.hn ops.atd ops.data.S1 ops.D1Tantd ops.D1Zerotd
      (fun b z => (ops.κtd_inv z : ℂ) * T_Gtot b z) a') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a' =>
    ((hD1Φs_p a').1.continuous.memLp_of_hasCompactSupport (hD1Φs_p a').2 : MemLp _ 2 volume).restrict _
  have hDΦs2_mem : ∀ a'', MemLp (evalFirstOrderOp S.hn ops.atd ops.data.S2 ops.D2Tantd ops.D2Zerotd
      (fun b z => (ops.κtd_inv z : ℂ) * T_Gtot b z) a'') 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a'' =>
    ((hD2Φs_p a'').1.continuous.memLp_of_hasCompactSupport (hD2Φs_p a'').2 : MemLp _ 2 volume).restrict _
  obtain ⟨hFd_eq_eval1_ts, hFv_eq_eval2_ts⟩ := q1_tanBessel_dbar_vartheta_match sys hU_sub hχ_cd hχ_sub
    hχ_eq ops.χtd ops.η₁ ops.hχtd_ts_Ky ops.hχtd_ts_img ops.hη₁_ts ops.atd ops.hatd_def ops.data
    ops.D1Tantd ops.D1Zerotd ops.D2Tantd ops.D2Zerotd
    ops.hD1T_sm ops.hD1Z_sm ops.hD2T_sm ops.hD2Z_sm W hW_sm hW₁_sm hW₁_dpq.2.2.2.1 ops.hchart_dbar_theta
    G_W F_dbar F_vartheta hGW_eq hFd_eq hFv_eq
  let wd : Q1WSchwartz ops χ₁ r δ m W Φ Φ_star :=
    { G_W := G_W
      G_Φ := G_Φ
      G_tot_sch := G_tot_sch
      T_Gtot := T_Gtot
      F_dbar := F_dbar
      F_vartheta := F_vartheta
      hGW := hGW
      hGW_eq := hGW_eq
      hGΦ := hGΦ
      hGΦ_eq_T := hGΦ_eq_T
      hGΦ_out_prop := hGΦ_out_prop
      hGt := hGt
      hGt_eq := fun _ _ _ => rfl
      hT := hT
      hTG_eq := hTG_eq
      hTG_out := hTG_out
      hTG_cd_cs := hTG_cd_cs
      hFd := hFd
      hFv := hFv
      hFd_eq := hFd_eq
      hFv_eq := hFv_eq
      hΦ_tc_eq := hΦ_tc_eq
      hΦs_tc_eq := hΦs_tc_eq
      hFd_eq_eval1_ts := hFd_eq_eval1_ts
      hFv_eq_eval2_ts := hFv_eq_eval2_ts
      hDΦs1_mem := hDΦs1_mem
      hDΦs2_mem := hDΦs2_mem }
  exact q1_tanBessel_for_W_ineq ops χ₁ hε0 hε1 hr_lo hr_hi m hrp_le hre_le bnds hδ W Φ Φ_star
    hΦ_dpq hΦs_dpq hW₁_dpq hQ1Diag_Φ hQ1_W_eq hQ1Diag_W_nn wd

/-- **Exit theorem (`pf-p10-kn-commutatorQ1`)**: uniform-in-`δ > 0` `Q₁` commutator inequality
for `T = locFormTanBessel S sys r δ m χ` applied to globally boundary-admissible smooth forms
`W ∈ SmoothOnClosureW9 S.Ω` when `0 < ε ≤ 1` and `r_prev ≤ r ≤ r_prev + ε / 2` (`r_prev ≥ 0`). -/
theorem q1_tanBessel_commutator_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ (W : PQForm n p q),
        C83.W9.SmoothOnClosureW9 S.Ω W →
        (∀ z ∈ frontier S.Ω, BoundaryCoords.VanishesNormalIntrinsic S z (W z)) →
        let T := TangentialBesselOp.locFormTanBessel S sys r δ m χ
        let T_star := tanBesselMetricAdjoint S sys r δ m χ
        S.Q1Diag (T W) ≤
          2 * (S.Q1 W (T_star (T W))).re +
            C * ((∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
                    ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
                      (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • W z) a.1 a.2) y‖ₑ ^ 2).toReal +
                 (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q + 1),
                    ‖TangentialBesselOp.tanBesselL2 r_prev δ m
                      (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.dbar W z) a.1 a.2) y‖ₑ ^ 2).toReal +
                 (∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p (q - 1),
                    ‖TangentialBesselOp.tanBesselL2 r_prev δ m
                      (C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • S.vartheta W z) a.1 a.2) y‖ₑ ^ 2).toReal +
                 S.Q1Diag W) := by
  classical
  let _ := hrp0
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  obtain ⟨data, hD1T_uc, hD1Z_uc, hD2T_uc, hD2Z_uc, hS_mat, hchart_dbar_theta, hq1_chart⟩ :=
    BoundaryCoords.q1_chart_expression S sys hp hqn
  let χtd : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then χ (sys.Ψinv y) else 0
  obtain ⟨hχtd_cd, hχtd_cs, _⟩ := contDiff_cutoff_chart sys hU_sub hχ_cd hχ_cs hχ_sub
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  let Ky : Set (C87.ChartSpace n) := sys.Ψ '' tsupport χ
  have hKy_comp : IsCompact Ky :=
    hχ_cs.isCompact.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono (hχ_sub.trans hU_sub))
  have hKy_sub_img : Ky ⊆ sys.Ψ '' sys.Uc := Set.image_mono (hχ_sub.trans hU_sub)
  have hχtd_ts_Ky : tsupport χtd ⊆ Ky := closure_minimal (fun y hy => by
    by_contra hnot; apply hy
    dsimp only [χtd]; split_ifs with hyUc
    · exact image_eq_zero_of_notMem_tsupport fun hm => hnot ⟨sys.Ψinv y, hm, sys.right_inv hyUc⟩
    · rfl) hKy_comp.isClosed
  have hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc := hχtd_ts_Ky.trans hKy_sub_img
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, hη₁_bdd, hη₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hKy_comp sys.isOpen_image hKy_sub_img
  have hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1 := fun y hy => hη₁_one y (hχtd_ts_Ky hy)
  let κtd_fn : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then η₁ y * sys.tildeKappa y else 0
  let κtd_inv : C87.ChartSpace n → ℝ := fun y => if y ∈ sys.Ψ '' sys.Uc then η₁ y * (sys.tildeKappa y)⁻¹ else 0
  have hκ_c_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa)
  have hκi_c_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn
      (sys.contDiffOn_tildeKappa.inv fun y hy => (sys.tildeKappa_pos hy).ne'))
  have hκ_fn_eq : κtd_fn = fun y => (if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * (sys.tildeKappa y : ℂ) else 0).re := by
    funext y; dsimp only [κtd_fn]; split_ifs
    · rw [← Complex.ofReal_mul, Complex.ofReal_re]
    · exact Complex.zero_re.symm
  have hκi_fn_eq : κtd_inv = fun y => (if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * Complex.ofRealCLM ((sys.tildeKappa y)⁻¹) else 0).re := by
    funext y; dsimp only [κtd_inv]; split_ifs
    · rw [Complex.ofRealCLM_apply, ← Complex.ofReal_mul, Complex.ofReal_re]
    · exact Complex.zero_re.symm
  have hκ_cd : ContDiff ℝ ∞ κtd_fn := hκ_fn_eq ▸ Complex.reCLM.contDiff.comp hκ_c_lift.1
  have hκ_cs : HasCompactSupport κtd_fn := hκ_fn_eq ▸ hκ_c_lift.2.1.comp_left Complex.zero_re
  have hκi_cd : ContDiff ℝ ∞ κtd_inv := hκi_fn_eq ▸ Complex.reCLM.contDiff.comp hκi_c_lift.1
  have hκi_cs : HasCompactSupport κtd_inv := hκi_fn_eq ▸ hκi_c_lift.2.1.comp_left Complex.zero_re
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  have hκ_nn : ∀ y, 0 ≤ κtd_fn y := fun y => by
    dsimp only [κtd_fn]; split_ifs with hyUc
    · exact mul_nonneg (hη₁_bdd y).1 (sys.tildeKappa_pos hyUc).le
    · exact le_rfl
  have hκ_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_fn y = η₁ y * sys.tildeKappa y := fun y hyUc => by
    dsimp only [κtd_fn]; simp only [hyUc, ↓reduceIte]
  have hκi_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → κtd_inv y = η₁ y * (sys.tildeKappa y)⁻¹ := fun y hyUc => by
    dsimp only [κtd_inv]; simp only [hyUc, ↓reduceIte]
  have hκ_inv_eq : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1 := fun y hy => by
    have hyUc := hχtd_ts_img hy
    rw [hκ_def y hyUc, hκi_def y hyUc, hη₁_ts y hy, one_mul, one_mul]
    exact mul_inv_cancel₀ (sys.tildeKappa_pos hyUc).ne'
  let K_tk : Set (C87.ChartSpace n) := tsupport χtd ∪ {sys.Ψ S.z₀}
  have hKtk_ne : K_tk.Nonempty := ⟨sys.Ψ S.z₀, Or.inr rfl⟩
  have hKtk_comp : IsCompact K_tk := hχtd_cs.isCompact.union isCompact_singleton
  have hKtk_sub : K_tk ⊆ sys.Ψ '' sys.Uc :=
    Set.union_subset hχtd_ts_img (Set.singleton_subset_iff.mpr ⟨S.z₀, sys.z₀_mem_Uc, rfl⟩)
  obtain ⟨y_min, hy_min_K, hy_min⟩ :=
    hKtk_comp.exists_isMinOn hKtk_ne (sys.contDiffOn_tildeKappa.continuousOn.mono hKtk_sub)
  let κ_min : ℝ := sys.tildeKappa y_min
  have hκmin0 : 0 < κ_min := sys.tildeKappa_pos (hKtk_sub hy_min_K)
  have hκ_lo : ∀ y ∈ tsupport χtd, κ_min ≤ κtd_fn y := fun y hy => by
    rw [hκ_def y (hχtd_ts_img hy), hη₁_ts y hy, one_mul]
    exact hy_min (Or.inl hy)
  obtain ⟨κ_max_raw, hκ_bdd_raw⟩ := hκ_cs.exists_bound_of_continuous hκ_cd.continuous
  let κ_max : ℝ := max κ_max_raw 0
  have hκmax0 : 0 ≤ κ_max := le_max_right _ _
  have hκ_bdd : ∀ y, |κtd_fn y| ≤ κ_max := fun y => by
    have h1 := hκ_bdd_raw y
    rw [Real.norm_eq_abs] at h1
    exact h1.trans (le_max_left _ _)
  let atd : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * (sys.aFn y : ℂ) else 0
  let atd_inv : C87.ChartSpace n → ℂ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * ((sys.aFn y : ℂ)⁻¹) else 0
  have hatd_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn)
  have hatdi_lift := contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).inv fun y hy =>
      Complex.ofReal_ne_zero.mpr (sys.aFn_pos hy).ne')
  have hatd_cd : ContDiff ℝ ∞ atd := hatd_lift.1
  have hatd_cs : HasCompactSupport atd := hatd_lift.2.1
  have hatdi_cd : ContDiff ℝ ∞ atd_inv := hatdi_lift.1
  have hatdi_cs : HasCompactSupport atd_inv := hatdi_lift.2.1
  have hatd_def : ∀ y, y ∈ sys.Ψ '' sys.Uc → atd y = (η₁ y : ℂ) * (sys.aFn y : ℂ) := fun y hyUc => by
    dsimp only [atd]; simp only [hyUc, ↓reduceIte]
  have hatd_inv_eq : ∀ y : C87.ChartSpace n, (χtd y : ℂ) * (atd y * atd_inv y) = (χtd y : ℂ) := fun y => by
    by_cases hy : y ∈ tsupport χtd
    · have hyUc := hχtd_ts_img hy
      have ha_ne : (sys.aFn y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sys.aFn_pos hyUc).ne'
      dsimp only [atd, atd_inv]
      simp only [hyUc, ↓reduceIte, hη₁_ts y hy, Complex.ofReal_one, one_mul, mul_inv_cancel₀ ha_ne, mul_one]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  let D1Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun i y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Tan i y a' b else 0
  let D1Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
    fun y a' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D1Zero y a' b else 0
  let D2Tantd : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun i y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Tan i y a'' b else 0
  let D2Zerotd : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
    fun y a'' b => if y ∈ sys.Ψ '' sys.Uc then (η₁ y : ℂ) * data.D2Zero y a'' b else 0
  have hD1T_p := fun i a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD1T_uc i a' b)
  have hD1Z_p := fun a' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD1Z_uc a' b)
  have hD2T_p := fun i a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD2T_uc i a'' b)
  have hD2Z_p := fun a'' b => contDiff_cutoff_chart_mul sys sys.isOpen_Uc Set.Subset.rfl hη₁_cd hη₁_cs hη₁_sub (hD2Z_uc a'' b)
  have hD1T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D1Tantd i y = (η₁ y : ℂ) • data.D1Tan i y := fun i y hy => by
    ext a' b; dsimp only [D1Tantd]; simp [hy]
  have hD1Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D1Zerotd y = (η₁ y : ℂ) • data.D1Zero y := fun y hy => by
    ext a' b; dsimp only [D1Zerotd]; simp [hy]
  have hD2T_sm : ∀ i y, y ∈ sys.Ψ '' sys.Uc → D2Tantd i y = (η₁ y : ℂ) • data.D2Tan i y := fun i y hy => by
    ext a'' b; dsimp only [D2Tantd]; simp [hy]
  have hD2Z_sm : ∀ y, y ∈ sys.Ψ '' sys.Uc → D2Zerotd y = (η₁ y : ℂ) • data.D2Zero y := fun y hy => by
    ext a'' b; dsimp only [D2Zerotd]; simp [hy]
  have hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y) := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  have hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0 := fun y hyUc => by
    dsimp only [χtd]; simp only [hyUc, ↓reduceIte]
  let ops : Q1CutOps p q S sys χ :=
    { data := data
      hchart_dbar_theta := hchart_dbar_theta
      hq1_chart := hq1_chart
      χtd := χtd
      hχtd_cd := hχtd_cd
      hχtd_cs := hχtd_cs
      hχtd_in := hχtd_in
      hχtd_out := hχtd_out
      hχC_cd := hχC_cd
      hχC_cs := hχC_cs
      hχtd_ts_Ky := hχtd_ts_Ky
      hχtd_ts_img := hχtd_ts_img
      η₁ := η₁
      hη₁_ts := hη₁_ts
      κtd_fn := κtd_fn
      κtd_inv := κtd_inv
      hκi_cd := hκi_cd
      hκi_cs := hκi_cs
      hκC_cd := hκC_cd
      hκC_cs := hκC_cs
      hκ_nn := hκ_nn
      hκ_def := hκ_def
      hκi_def := hκi_def
      hκ_inv_eq := hκ_inv_eq
      κ_min := κ_min
      κ_max := κ_max
      hκmin0 := hκmin0
      hκmax0 := hκmax0
      hκ_lo := hκ_lo
      hκ_bdd := hκ_bdd
      atd := atd
      hatd_cd := hatd_cd
      hatd_cs := hatd_cs
      hatd_def := hatd_def
      D1Tantd := D1Tantd
      D1Zerotd := D1Zerotd
      D2Tantd := D2Tantd
      D2Zerotd := D2Zerotd
      hD1T_cd := fun i a' b => (hD1T_p i a' b).1
      hD1T_cs := fun i a' b => (hD1T_p i a' b).2.1
      hD1Z_cd := fun a' b => (hD1Z_p a' b).1
      hD1Z_cs := fun a' b => (hD1Z_p a' b).2.1
      hD2T_cd := fun i a'' b => (hD2T_p i a'' b).1
      hD2T_cs := fun i a'' b => (hD2T_p i a'' b).2.1
      hD2Z_cd := fun a'' b => (hD2Z_p a'' b).1
      hD2Z_cs := fun a'' b => (hD2Z_p a'' b).2.1
      hD1T_sm := hD1T_sm
      hD1Z_sm := hD1Z_sm
      hD2T_sm := hD2T_sm
      hD2Z_sm := hD2Z_sm }
  obtain ⟨C_l2_1, _, h_l2_1⟩ := evalFirstOrderOp_comm_T_tan_L2_bound S hq1 r_prev r ε m hre_le hr_lo hr_hi
    hε0 hε1 χtd hχtd_cd hχtd_cs atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs hatd_inv_eq
    data.S1 D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1) data hS_mat
    D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1)
    D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
  obtain ⟨C_l2_2, _, h_l2_2⟩ := evalFirstOrderOp_comm_T_tan_L2_bound S hq1 r_prev r ε m hre_le hr_lo hr_hi
    hε0 hε1 χtd hχtd_cd hχtd_cs atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs hatd_inv_eq
    data.S2 D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1) data hS_mat
    D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1)
    D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
  obtain ⟨Cd1, Cl1, hCd1, hCl1, h_adj_1⟩ := evalFirstOrderOp_comm_T_tan_adjoint_pairing_bound S hq1 r_prev r ε m
    hrp_le hre_le hr_lo hr_hi hε0 hε1 χtd κtd_fn κtd_inv hχtd_cd hχtd_cs hκ_cd hκ_cs hκi_cd hκi_cs hκ_inv_eq
    atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs hatd_inv_eq data.S1 D1Tantd D1Zerotd
    (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1) data hS_mat
    D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1)
    D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
  obtain ⟨Cd2, Cl2, hCd2, hCl2, h_adj_2⟩ := evalFirstOrderOp_comm_T_tan_adjoint_pairing_bound S hq1 r_prev r ε m
    hrp_le hre_le hr_lo hr_hi hε0 hε1 χtd κtd_fn κtd_inv hχtd_cd hχtd_cs hκ_cd hκ_cs hκi_cd hκi_cs hκ_inv_eq
    atd atd_inv hatd_cd hatd_cs hatdi_cd hatdi_cs hatd_inv_eq data.S2 D2Tantd D2Zerotd
    (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1) data hS_mat
    D1Tantd D1Zerotd (fun i a' b => (hD1T_p i a' b).1) (fun i a' b => (hD1T_p i a' b).2.1)
    (fun a' b => (hD1Z_p a' b).1) (fun a' b => (hD1Z_p a' b).2.1)
    D2Tantd D2Zerotd (fun i a'' b => (hD2T_p i a'' b).1) (fun i a'' b => (hD2T_p i a'' b).2.1)
    (fun a'' b => (hD2Z_p a'' b).1) (fun a'' b => (hD2Z_p a'' b).2.1)
  let bnds : Q1CommBounds ops ε r_prev r m :=
    { C_l2_1 := C_l2_1
      C_l2_2 := C_l2_2
      Cd1 := Cd1
      Cl1 := Cl1
      Cd2 := Cd2
      Cl2 := Cl2
      hCd1 := hCd1
      hCl1 := hCl1
      hCd2 := hCd2
      hCl2 := hCl2
      h_l2_1 := fun {_} hδ => h_l2_1 hδ
      h_l2_2 := fun {_} hδ => h_l2_2 hδ
      h_adj_1 := fun {_} hδ {_} hτ => h_adj_1 hδ hτ
      h_adj_2 := fun {_} hδ {_} hτ => h_adj_2 hδ hτ }
  let C_pre : ℝ := q1CommPreConst n p q ops.κ_min ops.κ_max bnds.C_l2_1 bnds.C_l2_2 bnds.Cd1 bnds.Cl1 bnds.Cd2 bnds.Cl2
  refine ⟨max C_pre 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {δ} hδ W hW_sm hW_bc => ?_⟩
  dsimp only
  exact q1_tanBessel_commutator_for_W hp hq1 hqn hU hU_sub ops χ₁ hχ_cd hχ_cs hχ_sub
    hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hr_lo hr_hi m hm hrp_le hre_le hm0 bnds hδ W hW_sm hW_bc

end Q1Commutator

end Catlin.Standard.FourierSobolev.KN.CommutatorQ1

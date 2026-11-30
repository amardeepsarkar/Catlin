import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.C83.W9a.Subelliptic
import Catlin.C83.W9a.Leibniz
import Catlin.Standard.FourierSobolev.KN.ChartSobolev
import Catlin.Standard.FourierSobolev.KN.BoundaryCoords
import Catlin.Standard.FourierSobolev.KN.TangentialBesselOp
import Catlin.Standard.FourierSobolev.KN.CommutatorQ1
import Catlin.Standard.FourierSobolev.KN.NormalRecovery
import Catlin.Standard.FourierSobolev.KN.RegularizeElliptic
import Catlin.C83.W9c.MultFixed
import Catlin.Standard.FourierSobolev.KN.TanBesselSlice
import Catlin.Standard.FourierSobolev.KN.TanBesselCommEps

/-!
# Catlin.Standard.FourierSobolev.KN.SubellipticGain

Finite-stage half-step tangential bootstrap (`N = ⌈2 (s + ε) / ε⌉`, uniform in `δ > 0` and
`η ∈ (0, 1]`) followed by `η → 0+`, `δ → 0+`, and non-characteristic normal derivative recovery
via `NormalRecovery.normal_deriv_from_tangential` (`pf-p10-kn-subellipticGain`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.Standard.FourierSobolev.KN.SubellipticGain

section Helpers

/-- Division of a test function supported where `ζ₁ ≠ 0` by `ζ₁` (copy of the private helper of
`InteriorElliptic`). -/
private lemma testFn_div_of_ne_zero' {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {ζ₁ ψ : Cn n → ℂ} (hζ₁ : C87.IsTestFnOn U ζ₁)
    (hψ : C87.IsTestFnOn (U ∩ { z | ζ₁ z ≠ 0 }) ψ) :
    ∃ qψ : Cn n → ℂ, C87.IsTestFnOn (U ∩ { z | ζ₁ z ≠ 0 }) qψ ∧ ∀ z, qψ z * ζ₁ z = ψ z := by
  classical
  let V₀ : Set (Cn n) := U ∩ { z | ζ₁ z ≠ 0 }
  let qψ : Cn n → ℂ := fun z => if z ∈ V₀ then ψ z / ζ₁ z else 0
  have hV₀ : IsOpen V₀ := hU.inter (isClosed_singleton.isOpen_compl.preimage hζ₁.1.continuous)
  have hcd : ContDiff ℝ ∞ qψ := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ V₀
    · have heq : qψ =ᶠ[nhds z] fun w => ψ w * (ζ₁ w)⁻¹ :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨V₀, hV₀.mem_nhds hz, fun w hw => by
          dsimp [qψ]
          simp only [hw, ↓reduceIte, div_eq_mul_inv]⟩
      exact (hψ.1.contDiffAt.mul (hζ₁.1.contDiffAt.inv hz.2)).congr_of_eventuallyEq heq
    · have hz_ts : z ∉ tsupport ψ := fun hm => hz (hψ.2.2 hm)
      have heq : qψ =ᶠ[nhds z] fun _ => 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport ψ)ᶜ, (isClosed_tsupport ψ).isOpen_compl.mem_nhds hz_ts,
            fun w hw => by
              have hψ0 : ψ w = 0 := image_eq_zero_of_notMem_tsupport hw
              dsimp [qψ]
              split_ifs
              · exact div_eq_zero_iff.mpr (Or.inl hψ0)
              · rfl⟩
      exact contDiffAt_const.congr_of_eventuallyEq heq
  have hsupp_sub : Function.support qψ ⊆ Function.support ψ := fun z hz => by
    rw [Function.mem_support] at hz ⊢
    dsimp [qψ] at hz
    split_ifs at hz with hv
    · intro h0; exact hz (by rw [h0, zero_div])
    · exact False.elim (hz rfl)
  have hcs : HasCompactSupport qψ := hψ.2.1.mono hsupp_sub
  have hts : tsupport qψ ⊆ V₀ := (closure_mono hsupp_sub).trans hψ.2.2
  refine ⟨qψ, ⟨hcd, hcs, hts⟩, fun z => ?_⟩
  dsimp [qψ]
  split_ifs with hz
  · exact div_mul_cancel₀ _ hz.2
  · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hψ.2.2 hm)
    rw [zero_mul, hψ0]

/-- A chain `θ 0, θ 1, …, θ N` of real cutoffs supported in `V`, each identically `1` on an open
neighbourhood of the support of the next one, and `θ N ≡ 1` on an open neighbourhood of `K`. -/
private lemma exists_nested_cutoffs {n : ℕ} {K V : Set (Cn n)} (hK : IsCompact K) (hV : IsOpen V)
    (hKV : K ⊆ V) (N : ℕ) :
    ∃ θ : ℕ → Cn n → ℝ,
      (∀ k, ContDiff ℝ ∞ (θ k) ∧ HasCompactSupport (θ k) ∧ tsupport (θ k) ⊆ V) ∧
      (∀ k, k < N → ∃ O : Set (Cn n), IsOpen O ∧ tsupport (θ (k + 1)) ⊆ O ∧ ∀ z ∈ O, θ k z = 1) ∧
      ∃ O : Set (Cn n), IsOpen O ∧ K ⊆ O ∧ ∀ z ∈ O, θ N z = 1 := by
  classical
  induction N with
  | zero =>
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, -, O, hO, hKO, hO1⟩ :=
      Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hK hV hKV
    exact ⟨fun _ => χ, fun _ => ⟨hχ_cd, hχ_cs, hχ_ts⟩, fun k hk => absurd hk (Nat.not_lt_zero k),
      O, hO, hKO, hO1⟩
  | succ N ih =>
    obtain ⟨θ, hθ, hnest, O, hO, hKO, hO1⟩ := ih
    obtain ⟨χ, hχ_cd, hχ_cs, hχ_ts, -, O', hO', hKO', hO'1⟩ :=
      Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hK (hO.inter hV)
        (Set.subset_inter hKO hKV)
    refine ⟨fun k => if k ≤ N then θ k else χ, fun k => ?_, fun k hk => ?_, O', hO', hKO', ?_⟩
    · by_cases hkN : k ≤ N
      · simp only [if_pos hkN]; exact hθ k
      · simp only [if_neg hkN]
        exact ⟨hχ_cd, hχ_cs, hχ_ts.trans Set.inter_subset_right⟩
    · by_cases hk1 : k + 1 ≤ N
      · obtain ⟨O₁, hO₁, hts, h1⟩ := hnest k (by omega)
        refine ⟨O₁, hO₁, ?_, fun z hz => ?_⟩
        · simp only [if_pos hk1]; exact hts
        · simp only [if_pos (show k ≤ N by omega)]; exact h1 z hz
      · have hkN : k = N := by omega
        subst hkN
        refine ⟨O, hO, ?_, fun z hz => ?_⟩
        · simp only [if_neg hk1]; exact hχ_ts.trans Set.inter_subset_left
        · simp only [le_refl, if_true]; exact hO1 z hz
    · intro z hz
      simp only [show ¬ (N + 1 ≤ N) by omega, if_false]
      exact hO'1 z hz

end Helpers

section ChartL2Helpers

/-! Adapted copies of private chart-`L²` helpers of `CommutatorQ1` (lines 33-144, 444-1355
there). -/

open MeasureTheory
open scoped ENNReal Topology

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

/-- A positive lower bound of `tildeKappa` on the chart image of `closure Ω ∩ K`, depending only
on the compact `K ⊆ Uc`. -/
private lemma exists_tildeKappa_lower {n : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) :
    ∃ k0 : ℝ, 0 < k0 ∧ ∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), k0 ≤ sys.tildeKappa y := by
  have hKcl_comp : IsCompact (closure S.Ω ∩ K) := hK_comp.inter_left isClosed_closure
  have hKcl_sub : closure S.Ω ∩ K ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hImg_comp : IsCompact (sys.Ψ '' (closure S.Ω ∩ K)) :=
    hKcl_comp.image_of_continuousOn (sys.smooth_Ψ.continuousOn.mono hKcl_sub)
  have hImg_sub : sys.Ψ '' (closure S.Ω ∩ K) ⊆ sys.Ψ '' sys.Uc := Set.image_mono hKcl_sub
  by_cases hne : (sys.Ψ '' (closure S.Ω ∩ K)).Nonempty
  · obtain ⟨y₀, hy₀, hy₀_min⟩ :=
      hImg_comp.exists_isMinOn hne (sys.contDiffOn_tildeKappa.continuousOn.mono hImg_sub)
    exact ⟨sys.tildeKappa y₀, sys.tildeKappa_pos (hImg_sub hy₀), fun y hy => hy₀_min hy⟩
  · exact ⟨1, zero_lt_one, fun y hy => absurd ⟨y, hy⟩ hne⟩

/-- Chart-`L²` bound for `tildeCoeff` of a form vanishing off a compact `K ⊆ Uc`, with the
constant `k0⁻¹` taken as a hypothesis (so it is uniform in `v`). -/
private lemma memLp_tildeCoeff_of_compact_cutoff {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {K : Set (Cn n)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ sys.Uc) {v : PQForm n p q} (hv : C83.W9.MemL2Form S v)
    (hv_van : ∀ z ∈ S.Ω, z ∉ K → v z = 0) {k0 : ℝ} (hk0_pos : 0 < k0)
    (hk0 : ∀ y ∈ sys.Ψ '' (closure S.Ω ∩ K), k0 ≤ sys.tildeKappa y) :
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


/-- `L²(Ω)` finiteness of the half-space energy of an `L²` chart function. -/
private lemma lintegral_halfSpace_enorm_sq_lt_top {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2 < ⊤ :=
  (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
    hf.aestronglyMeasurable).mp hf.eLpNorm_lt_top |> fun h => by simpa using h

/-- Measurability and finiteness of the half-space energy of `Λ_tan^{t, δ, m} f`. -/
private lemma tanBesselL2_halfSpace_facts {n : ℕ} {t : ℝ} {m : ℕ} (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    AEMeasurable (fun y => ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2)
        (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m f y‖ₑ ^ 2 < ⊤ := by
  obtain ⟨h1, -⟩ := memLp_tanBesselL2_halfSpace t m hm hδ hf
  exact ⟨h1.aestronglyMeasurable.enorm.pow_const 2, lintegral_halfSpace_enorm_sq_lt_top h1⟩

private lemma fiberNormSq_real_smul' {n p q : ℕ} (S : C83.W9.Setting n) (z : Cn n)
    (r : ℝ) (f : FormFiber n p q) :
    S.fiberNormSq z ((r : ℂ) • f) = r ^ 2 * S.fiberNormSq z f := by
  change (C87.fiberMetricInner (S.G z) ((r : ℂ) • f) ((r : ℂ) • f)).re =
    r ^ 2 * (C87.fiberMetricInner (S.G z) f f).re
  rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

private lemma memL2Form_real_smul' {n p q : ℕ} {S : C83.W9.Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) {C : ℝ} (hφ_bd : ∀ z, |φ z| ≤ C)
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    C83.W9.MemL2Form S (fun z => (φ z : ℂ) • u z) := by
  refine ⟨((Complex.ofRealCLM.continuous.comp hφ_cont).aestronglyMeasurable).smul hu.1, ?_⟩
  have hasm : AEStronglyMeasurable
      (fun z => S.fiberNormSq z ((φ z : ℂ) • u z)) (S.dVg.restrict S.Ω) := by
    have heq : (fun z => S.fiberNormSq z ((φ z : ℂ) • u z)) =
        fun z => (φ z) ^ 2 * S.fiberNormSq z (u z) :=
      funext fun z => fiberNormSq_real_smul' S z (φ z) (u z)
    rw [heq]
    exact (hφ_cont.pow 2).aestronglyMeasurable.mul hu.2.aestronglyMeasurable
  refine (hu.2.const_mul (C ^ 2)).mono' hasm ?_
  filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ C ^ 2 := by
    nlinarith [abs_nonneg (φ z), hφ_bd z, sq_abs (φ z)]
  change ‖S.fiberNormSq z ((φ z : ℂ) • u z)‖ ≤ C ^ 2 * S.fiberNormSq z (u z)
  rw [fiberNormSq_real_smul', Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hu_nn)]
  exact mul_le_mul_of_nonneg_right hsq hu_nn

private lemma l2NormSq_real_smul_le' {n p q : ℕ} {S : C83.W9.Setting n}
    {φ : Cn n → ℝ} (hφ_cont : Continuous φ) {C : ℝ} (hφ_bd : ∀ z, |φ z| ≤ C)
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    S.l2NormSq (fun z => (φ z : ℂ) • u z) ≤ C ^ 2 * S.l2NormSq u := by
  have hzu := memL2Form_real_smul' hφ_cont hφ_bd hu
  unfold C83.W9.Setting.l2NormSq
  rw [← integral_const_mul]
  refine setIntegral_mono_on hzu.2 (hu.2.const_mul (C ^ 2))
    S.isOpen_Ω.measurableSet fun z hz => ?_
  have hu_nn : 0 ≤ S.fiberNormSq z (u z) :=
    C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) (u z)
  have hsq : (φ z) ^ 2 ≤ C ^ 2 := by
    nlinarith [abs_nonneg (φ z), hφ_bd z, sq_abs (φ z)]
  change S.fiberNormSq z ((φ z : ℂ) • u z) ≤ C ^ 2 * S.fiberNormSq z (u z)
  rw [fiberNormSq_real_smul']
  exact mul_le_mul_of_nonneg_right hsq hu_nn

/-- Chart data of a compactly supported real cutoff `χ` with `tsupport χ ⊆ Uc`: for every `L²`
form `u`, the frame coefficients of `χ • u` are chart-`L²` on the half-space with the uniform
bound `∑_a ‖(χ u)~_a‖² ≤ K ‖u‖²`. -/
private lemma tildeCoeff_cutoff_bound {n p : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ sys.Uc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {q' : ℕ} (u : PQForm n p q'), C83.W9.MemL2Form S u →
      (∀ I J, MemLp (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) 2
          (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        MemLp (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J) 2 volume) ∧
      ∑ a : FormIdx n p q', (∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2) ≤
        ENNReal.ofReal (K * S.l2NormSq u) := by
  obtain ⟨k0, hk0, hk0'⟩ := exists_tildeKappa_lower S sys hχ_cs.isCompact hχ_sub
  obtain ⟨Cχ, hCχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
  have hbd : ∀ z, |χ z| ≤ Cχ := fun z => by simpa [Real.norm_eq_abs] using hCχ z
  refine ⟨k0⁻¹ * Cχ ^ 2, by positivity, fun {q'} u hu => ?_⟩
  have hv := memL2Form_real_smul' hχ_cd.continuous hbd hu
  have hvan : ∀ z ∈ S.Ω, z ∉ tsupport χ → (fun z => (χ z : ℂ) • u z) z = 0 := fun z _ hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  obtain ⟨hmem, hsum⟩ :=
    memLp_tildeCoeff_of_compact_cutoff S sys hχ_cs.isCompact hχ_sub hv hvan hk0 hk0'
  refine ⟨fun I J => ⟨(hmem I J).1, (hmem I J).2.1⟩, hsum.trans ?_⟩
  have hl2 := l2NormSq_real_smul_le' hχ_cd.continuous hbd hu
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hk0.le)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc k0⁻¹ * S.l2NormSq (fun z => (χ z : ℂ) • u z) ≤ k0⁻¹ * (Cχ ^ 2 * S.l2NormSq u) :=
        mul_le_mul_of_nonneg_left hl2 (inv_nonneg.mpr hk0.le)
    _ = k0⁻¹ * Cχ ^ 2 * S.l2NormSq u := by ring

-- copies of `normSqH` helpers of `CommutatorQ1` (lines 5157-5175, 5260-5271, 5331-5389,
-- 10501-10541 there)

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


end ChartL2Helpers

section DbarLinear

/-! Linearity of `weakDbar` and `dbarStar` on `DomQ` up to `dVg`-null sets (adapted from private
lemmas of `C83.W9b.DbarNeumannSolution` and `W9KohnNirenberg`). -/

open C83.W9 MeasureTheory

private lemma integrableOn_coeff_of_memL2Form' {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q) :
    IntegrableOn (PQForm.coeff u I J) S.Ω volume := by
  rw [W9KohnNirenberg.memL2Form_iff_memEuclidL2Form] at hu
  have hm : AEStronglyMeasurable (PQForm.coeff u I J) (volume.restrict S.Ω) :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hu.1
  have hl2 : IntegrableOn (fun z => ‖PQForm.coeff u I J z‖ ^ 2) S.Ω volume := by
    refine hu.2.mono' (hm.norm.pow 2) ?_
    filter_upwards with z
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle : ‖PQForm.coeff u I J z‖ ≤ ‖u z‖ := PiLp.norm_apply_le (u z) (I, J)
    exact sq_le_sq' (by linarith [norm_nonneg (PQForm.coeff u I J z)]) hle
  have hfin : volume S.Ω < ⊤ :=
    lt_of_le_of_lt (measure_mono subset_closure) S.isCompact_closure.measure_lt_top
  have hdom : IntegrableOn (fun z => 1 + ‖PQForm.coeff u I J z‖ ^ 2) S.Ω volume :=
    (integrableOn_const hfin.ne).add hl2
  refine hdom.mono' hm ?_
  filter_upwards with z
  nlinarith [sq_nonneg (‖PQForm.coeff u I J z‖ - 1), norm_nonneg (PQForm.coeff u I J z)]

private lemma integrableOn_coeff_mul_testFn' {n p q : ℕ} {S : C83.W9.Setting n}
    {u : PQForm n p q} (hu : MemL2Form S u) (I : MultiIdx n p) (K : MultiIdx n q)
    {η : Cn n → ℂ} (hη_cont : Continuous η) (hη_cs : HasCompactSupport η) :
    IntegrableOn (fun z => PQForm.coeff u I K z * η z) S.Ω volume := by
  obtain ⟨C, hC⟩ := hη_cs.exists_bound_of_continuous hη_cont
  exact (integrableOn_coeff_of_memL2Form' hu I K).mul_bdd hη_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

private lemma isTestFnOn_dzbar' {n : ℕ} {Ω : Set (Cn n)} {f : Cn n → ℂ}
    (hf : C87.IsTestFnOn Ω f) (k : Fin n) : C87.IsTestFnOn Ω (dzbar k f) := by
  have hfn : dzbar k f = CConvexGromov.dbarPartial k f :=
    funext fun z => dzbar_eq_dbarPartial k f z
  rw [hfn]
  exact ⟨CConvexGromov.contDiff_dbarPartial hf.1 (by simp) k,
    (CConvexGromov.IsTestFn.dbarPartial hf k).2.1,
    (CConvexGromov.IsTestFn.dbarPartial hf k).2.2⟩

private lemma isWeakDbar_sub' {n p q : ℕ} {S : C83.W9.Setting n} {u₁ u₂ : PQForm n p q}
    {g₁ g₂ : PQForm n p (q + 1)}
    (h₁ : IsWeakDbar S u₁ g₁) (h₂ : IsWeakDbar S u₂ g₂) :
    IsWeakDbar S (u₁ - u₂) (g₁ - g₂) := by
  refine ⟨W9KohnNirenberg.memL2Form_sub h₁.1 h₂.1, W9KohnNirenberg.memL2Form_sub h₁.2.1 h₂.2.1,
    fun I J ψ hψ => ?_⟩
  have hlhs : (∫ z in S.Ω, PQForm.coeff (g₁ - g₂) I J z * ψ z) =
      (∫ z in S.Ω, PQForm.coeff g₁ I J z * ψ z) -
        (∫ z in S.Ω, PQForm.coeff g₂ I J z * ψ z) := by
    have hi1 := integrableOn_coeff_mul_testFn' h₁.2.1 I J hψ.1.continuous hψ.2.1
    have hi2 := integrableOn_coeff_mul_testFn' h₂.2.1 I J hψ.1.continuous hψ.2.1
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    change (FormFiber.coeff (g₁ z - g₂ z) I J) * ψ z = _
    simp only [FormFiber.coeff, PiLp.sub_apply, sub_mul]
    rfl
  have hrhs : ∀ k : {i // i ∈ J.1},
      (∫ z in S.Ω, PQForm.coeff (u₁ - u₂) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        (∫ z in S.Ω, PQForm.coeff u₁ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) -
          (∫ z in S.Ω, PQForm.coeff u₂ I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) := by
    intro k
    have hdz := isTestFnOn_dzbar' hψ k.1
    have hi1 := integrableOn_coeff_mul_testFn' h₁.1 I (MultiIdx.erase J k.1 k.2)
      hdz.1.continuous hdz.2.1
    have hi2 := integrableOn_coeff_mul_testFn' h₂.1 I (MultiIdx.erase J k.1 k.2)
      hdz.1.continuous hdz.2.1
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    change (FormFiber.coeff (u₁ z - u₂ z) I _) * dzbar k.1 ψ z = _
    simp only [FormFiber.coeff, PiLp.sub_apply, sub_mul]
    rfl
  rw [hlhs, h₁.2.2 I J ψ hψ, h₂.2.2 I J ψ hψ]
  simp only [hrhs, mul_sub, Finset.sum_sub_distrib]
  ring

private lemma isDbarStar_sub' {n p q : ℕ} {S : C83.W9.Setting n} (hq_pos : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} {w₁ w₂ : PQForm n p (q - 1)}
    (h₁ : IsDbarStar S u₁ w₁) (h₂ : IsDbarStar S u₂ w₂) :
    IsDbarStar S (u₁ - u₂) (w₁ - w₂) := by
  obtain ⟨hqn, hu1, hrest1⟩ := h₁
  obtain ⟨_, hu2, hrest2⟩ := h₂
  simp only [hq_pos, ↓reduceIte] at hrest1 hrest2
  refine ⟨hqn, W9KohnNirenberg.memL2Form_sub hu1 hu2, ?_⟩
  simp only [hq_pos, ↓reduceIte]
  refine ⟨W9KohnNirenberg.memL2Form_sub hrest1.1 hrest2.1, fun v g hvg => ?_⟩
  rw [W9KohnNirenberg.l2Inner_sub_right hvg.2.1 hu1 hu2,
    W9KohnNirenberg.l2Inner_sub_right hvg.1 hrest1.1 hrest2.1, hrest1.2 v g hvg, hrest2.2 v g hvg]

private lemma l2NormSq_congr_ae' {n p q : ℕ} {S : C83.W9.Setting n} {u v : PQForm n p q}
    (h : u =ᵐ[S.dVg.restrict S.Ω] v) : S.l2NormSq u = S.l2NormSq v := by
  unfold C83.W9.Setting.l2NormSq
  refine integral_congr_ae ?_
  filter_upwards [h] with z hz
  rw [hz]

/-- `‖∂̄ u - ∂̄ v‖ = ‖∂̄ (u - v)‖` on `DomQ`. -/
private lemma l2NormSq_weakDbar_sub {n p q : ℕ} {S : C83.W9.Setting n} {u v : PQForm n p q}
    (hu : u ∈ DomQ S p q) (hv : v ∈ DomQ S p q) :
    S.l2NormSq (S.weakDbar u - S.weakDbar v) = S.l2NormSq (S.weakDbar (u - v)) := by
  have h := isWeakDbar_sub' (Setting.weakDbar_spec hu.1) (Setting.weakDbar_spec hv.1)
  have hmem : u - v ∈ DomDbar S p q := ⟨_, h⟩
  exact l2NormSq_congr_ae' (W9KohnNirenberg.isWeakDbar_unique_ae h (Setting.weakDbar_spec hmem))

/-- `‖∂̄* u - ∂̄* v‖ = ‖∂̄* (u - v)‖` on `DomQ` (`1 ≤ q`). -/
private lemma l2NormSq_dbarStar_sub {n p q : ℕ} {S : C83.W9.Setting n} (hq1 : 1 ≤ q)
    {u v : PQForm n p q} (hu : u ∈ DomQ S p q) (hv : v ∈ DomQ S p q) :
    S.l2NormSq (S.dbarStar u - S.dbarStar v) = S.l2NormSq (S.dbarStar (u - v)) := by
  have h := isDbarStar_sub' hq1 (Setting.dbarStar_spec hu.2) (Setting.dbarStar_spec hv.2)
  have hmem : u - v ∈ DomDbarStar S p q := ⟨_, h⟩
  exact l2NormSq_congr_ae' (W9KohnNirenberg.isDbarStar_unique_ae h (Setting.dbarStar_spec hmem))

end DbarLinear

section SmoothCutoffCopies

/-! Copies of private helpers of `TangentialBesselOp` (lines 2091-2310 there) and
`CommutatorQ1` (lines 200-212, 355-373 there). -/

open Filter Topology

private lemma continuous_clm_compCMM {ι D G₁ G₂ : Type*}
    [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
    [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
    (Φ : G₁ →L[ℝ] G₂) :
    Continuous (fun M : ContinuousMultilinearMap ℝ (fun _ : ι => D) G₁ =>
      Φ.compContinuousMultilinearMap M) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : ι => D) G₁ →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : ι => D) G₂ :=
    LinearMap.mkContinuous
      { toFun := Φ.compContinuousMultilinearMap
        map_add' := fun M₁ M₂ => by ext v; simp
        map_smul' := fun r M => by ext v; simp }
      ‖Φ‖ (fun M => Φ.norm_compContinuousMultilinearMap_le M)
  exact L.continuous

private lemma ckInterClosureW9_of_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k l : ℕ} (hkl : k ≤ l)
    {I O : Set E} {f : E → F} (h : C83.W9.CkInterClosureW9 l I O f) :
    C83.W9.CkInterClosureW9 k I O f :=
  ⟨h.1.of_le (by exact_mod_cast hkl), h.2.1, fun m hm1 hmk => h.2.2 m hm1 (hmk.trans hkl)⟩

private lemma ckInterClosureW9_of_contDiff {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (I O : Set E)
    {f : E → F} (hf : ContDiff ℝ ∞ f) :
    C83.W9.CkInterClosureW9 k I O f := by
  refine ⟨hf.contDiffOn.of_le (by exact_mod_cast le_top), hf.continuous.continuousOn,
    fun m _ _ => ⟨iteratedFDeriv ℝ m f, ?_, fun x _ => rfl⟩⟩
  exact (hf.continuous_iteratedFDeriv (by simp)).continuousOn

private lemma ckInterClosureW9_add {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {I O : Set E}
    (hI : IsOpen I) (hO : IsOpen O) {f g : E → F}
    (hf : C83.W9.CkInterClosureW9 k I O f) (hg : C83.W9.CkInterClosureW9 k I O g) :
    C83.W9.CkInterClosureW9 k I O (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm1, hDm1_cont, hDm1_eq⟩ := hf.2.2 m hm1 hmk
  obtain ⟨Dm2, hDm2_cont, hDm2_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨Dm1 + Dm2, hDm1_cont.add hDm2_cont, fun x hx => ?_⟩
  have hm_le : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
  have hf_at : ContDiffAt ℝ m f x :=
    (hf.1.of_le hm_le).contDiffAt ((hO.inter hI).mem_nhds hx)
  have hg_at : ContDiffAt ℝ m g x :=
    (hg.1.of_le hm_le).contDiffAt ((hO.inter hI).mem_nhds hx)
  dsimp only [Pi.add_apply]
  rw [hDm1_eq x hx, hDm2_eq x hx, iteratedFDeriv_add_apply hf_at hg_at]

private lemma ckInterClosureW9_sum {E F ι' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {I O : Set E}
    (hI : IsOpen I) (hO : IsOpen O) (s : Finset ι') (f : ι' → E → F)
    (hf : ∀ i ∈ s, C83.W9.CkInterClosureW9 k I O (f i)) :
    C83.W9.CkInterClosureW9 k I O (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact C83.W9.CkInterClosureW9.zero k I O
  | @insert a s ha ih =>
      have h_eq : (fun x => ∑ i ∈ insert a s, f i x) =
          f a + fun x => ∑ i ∈ s, f i x := by
        ext x
        simp [Finset.sum_insert ha]
      rw [h_eq]
      exact ckInterClosureW9_add hI hO (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma ckInterClosureW9_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Φ : F →L[ℝ] G) {k : ℕ} {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {f : E → F}
    (hf : C83.W9.CkInterClosureW9 k I O f) :
    C83.W9.CkInterClosureW9 k I O (fun x => Φ (f x)) := by
  refine ⟨(Φ.contDiff.of_le le_top).comp_contDiffOn hf.1, Φ.continuous.comp_continuousOn hf.2.1,
    fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf.2.2 m hm1 hmk
  refine ⟨fun x => Φ.compContinuousMultilinearMap (Dm x),
    (continuous_clm_compCMM Φ).comp_continuousOn hDm_cont, fun x hx => ?_⟩
  have hm_le : (m : WithTop ℕ∞) ≤ (k : WithTop ℕ∞) := by exact_mod_cast hmk
  have hf_at : ContDiffAt ℝ k f x := hf.1.contDiffAt ((hO.inter hI).mem_nhds hx)
  dsimp only
  rw [hDm_eq x hx]
  exact (Φ.iteratedFDeriv_comp_left hf_at hm_le).symm

private noncomputable def evalCMM {ι D G : Type*} [Fintype ι] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (v : ι → D) :
    ContinuousMultilinearMap ℝ (fun _ : ι => D) G →L[ℝ] G :=
  LinearMap.mkContinuous
    { toFun := fun M => M v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ i : ι, ‖v i‖) (fun M => by rw [mul_comm]; exact M.le_opNorm v)

private lemma ckInterClosureW9_fderiv_of_D1 {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I O : Set E} (hI : IsOpen I) (hO : IsOpen O)
    {f : E → F} {D₁ : E → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) F}
    (hD₁_cont : ContinuousOn D₁ (O ∩ closure I))
    (hD₁_eq : ∀ x ∈ O ∩ I, D₁ x = iteratedFDeriv ℝ 1 f x)
    {k : ℕ} (hk : C83.W9.CkInterClosureW9 (k + 1) I O f) :
    let df : E → (E →L[ℝ] F) := fun x =>
      evalCMM (0 : Fin 0 → E) (continuousMultilinearCurryRightEquiv' ℝ 0 E F (D₁ x))
    C83.W9.CkInterClosureW9 k I O df ∧ (∀ x ∈ O ∩ I, df x = fderiv ℝ f x) := by
  intro df
  have hO_I : IsOpen (O ∩ I) := hO.inter hI
  have hdf_eq : ∀ x ∈ O ∩ I, df x = fderiv ℝ f x := by
    intro x hx
    have h0 : df x = (continuousMultilinearCurryRightEquiv' ℝ 0 E F (D₁ x)) 0 := rfl
    rw [h0, hD₁_eq x hx, iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply, iteratedFDeriv_zero_apply]
  have hdf_cd : ContDiffOn ℝ k df (O ∩ I) := by
    have hfd : ContDiffOn ℝ k (fderiv ℝ f) (O ∩ I) :=
      hk.1.fderiv_of_isOpen hO_I (by norm_cast)
    exact hfd.congr hdf_eq
  have hdf_cont : ContinuousOn df (O ∩ closure I) :=
    ((evalCMM (0 : Fin 0 → E)).continuous.comp
      (continuousMultilinearCurryRightEquiv' ℝ 0 E F).continuous).comp_continuousOn hD₁_cont
  refine ⟨⟨hdf_cd, hdf_cont, fun m hm1 hmk => ?_⟩, hdf_eq⟩
  obtain ⟨Dm1, hDm1_cont, hDm1_eq⟩ := hk.2.2 (m + 1) (by omega) (by omega)
  refine ⟨fun x => continuousMultilinearCurryRightEquiv' ℝ m E F (Dm1 x),
    (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn hDm1_cont,
    fun x hx => ?_⟩
  have hev : df =ᶠ[𝓝 x] fderiv ℝ f :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, hO_I.mem_nhds hx, hdf_eq⟩
  dsimp only
  rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, hDm1_eq x hx, iteratedFDeriv_succ_eq_comp_right,
    Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma ckInterClosureW9_fderiv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {I O : Set E}
    (hI : IsOpen I) (hO : IsOpen O) {f : E → F}
    (hk : C83.W9.CkInterClosureW9 (k + 1) I O f) :
    ∃ df : E → (E →L[ℝ] F),
      C83.W9.CkInterClosureW9 k I O df ∧ (∀ x ∈ O ∩ I, df x = fderiv ℝ f x) := by
  obtain ⟨D₁, hD₁_cont, hD₁_eq⟩ := hk.2.2 1 (by omega) (by omega)
  exact ⟨_, ckInterClosureW9_fderiv_of_D1 hI hO hD₁_cont hD₁_eq hk⟩

private lemma ckInterClosureW9_bilinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) :
    ∀ (k : ℕ) {F₁ F₂ G : Type*}
      [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
      [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
      [NormedAddCommGroup G] [NormedSpace ℝ G]
      (B : F₁ →L[ℝ] F₂ →L[ℝ] G) {f₁ : E → F₁} {f₂ : E → F₂},
      C83.W9.CkInterClosureW9 k I O f₁ → C83.W9.CkInterClosureW9 k I O f₂ →
      C83.W9.CkInterClosureW9 k I O (fun x => B (f₁ x) (f₂ x)) := by
  intro k
  induction k with
  | zero =>
      intro F₁ F₂ G _ _ _ _ _ _ B f₁ f₂ h₁ h₂
      have hcont : ContinuousOn (fun x => B (f₁ x) (f₂ x)) (O ∩ closure I) :=
        (B.continuous.comp_continuousOn h₁.2.1).clm_apply h₂.2.1
      have hcd : ContDiffOn ℝ (0 : ℕ) (fun x => B (f₁ x) (f₂ x)) (O ∩ I) := by
        simpa [contDiffOn_zero] using (B.continuous.comp_continuousOn h₁.1.continuousOn).clm_apply h₂.1.continuousOn
      exact ⟨hcd, hcont, fun m hm1 hmk => by omega⟩
  | succ k ih =>
      intro F₁ F₂ G _ _ _ _ _ _ B f₁ f₂ h₁ h₂
      have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun x => B (f₁ x) (f₂ x)) (O ∩ I) :=
        ((B.contDiff.of_le le_top).comp_contDiffOn h₁.1).clm_apply h₂.1
      have hcont : ContinuousOn (fun x => B (f₁ x) (f₂ x)) (O ∩ closure I) :=
        (B.continuous.comp_continuousOn h₁.2.1).clm_apply h₂.2.1
      refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
      by_cases hm_le : m ≤ k
      · exact (ih B (ckInterClosureW9_of_le (Nat.le_succ k) h₁)
          (ckInterClosureW9_of_le (Nat.le_succ k) h₂)).2.2 m hm1 hm_le
      · have hm_eq : m = k + 1 := by omega
        subst hm_eq
        let b_E := Module.finBasis ℝ E
        refine FourierSobolev.exists_continuousOn_iteratedFDeriv_of_basisPartials b_E fun α => ?_
        let w : E := b_E (α (Fin.last k))
        obtain ⟨df₁, hdf₁_sm, hdf₁_eq⟩ := ckInterClosureW9_fderiv hI hO h₁
        obtain ⟨df₂, hdf₂_sm, hdf₂_eq⟩ := ckInterClosureW9_fderiv hI hO h₂
        let df₁_w : E → F₁ := fun x => ContinuousLinearMap.apply ℝ F₁ w (df₁ x)
        let df₂_w : E → F₂ := fun x => ContinuousLinearMap.apply ℝ F₂ w (df₂ x)
        have hdf₁_w_sm : C83.W9.CkInterClosureW9 k I O df₁_w :=
          ckInterClosureW9_comp_clm (ContinuousLinearMap.apply ℝ F₁ w) hI hO hdf₁_sm
        have hdf₂_w_sm : C83.W9.CkInterClosureW9 k I O df₂_w :=
          ckInterClosureW9_comp_clm (ContinuousLinearMap.apply ℝ F₂ w) hI hO hdf₂_sm
        let sum_w : E → G := fun x => B (df₁_w x) (f₂ x) + B (f₁ x) (df₂_w x)
        have hsum_sm : C83.W9.CkInterClosureW9 k I O sum_w :=
          ckInterClosureW9_add hI hO
            (ih B hdf₁_w_sm (ckInterClosureW9_of_le (Nat.le_succ k) h₂))
            (ih B (ckInterClosureW9_of_le (Nat.le_succ k) h₁) hdf₂_w_sm)
        have hO_I : IsOpen (O ∩ I) := hO.inter hI
        have hsum_eq : ∀ x ∈ O ∩ I,
            sum_w x = fderiv ℝ (fun y => B (f₁ y) (f₂ y)) x w := by
          intro x hx
          have hf₁_d : DifferentiableAt ℝ f₁ x :=
            (h₁.1.differentiableOn (by simp)).differentiableAt (hO_I.mem_nhds hx)
          have hf₂_d : DifferentiableAt ℝ f₂ x :=
            (h₂.1.differentiableOn (by simp)).differentiableAt (hO_I.mem_nhds hx)
          have hderiv := ((B.hasFDerivAt.comp x hf₁_d.hasFDerivAt).clm_apply
            hf₂_d.hasFDerivAt).fderiv
          have happ := congrArg (fun L : E →L[ℝ] G => L w) hderiv
          simp only [add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.flip_apply] at happ
          change (fderiv ℝ (fun y => B (f₁ y) (f₂ y)) x) w =
              B (f₁ x) ((fderiv ℝ f₂ x) w) + B ((fderiv ℝ f₁ x) w) (f₂ x) at happ
          dsimp only [sum_w, df₁_w, df₂_w, ContinuousLinearMap.apply_apply]
          rw [hdf₁_eq x hx, hdf₂_eq x hx, happ, add_comm]
        cases k with
        | zero =>
            refine ⟨sum_w, hsum_sm.2.1, fun x hx => ?_⟩
            rw [hsum_eq x hx, iteratedFDeriv_succ_apply_right, iteratedFDeriv_zero_apply]
        | succ k' =>
            obtain ⟨Dk, hDk_cont, hDk_eq⟩ := hsum_sm.2.2 (k' + 1) (by omega) le_rfl
            let ev : ContinuousMultilinearMap ℝ (fun _ : Fin (k' + 1) => E) G →L[ℝ] G :=
              evalCMM (fun r => b_E (α r.castSucc))
            refine ⟨fun x => ev (Dk x), ev.continuous.comp_continuousOn hDk_cont, fun x hx => ?_⟩
            have hev : sum_w =ᶠ[𝓝 x]
                (ContinuousLinearMap.apply ℝ G w ∘ fderiv ℝ (fun z => B (f₁ z) (f₂ z))) :=
              Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, hO_I.mem_nhds hx, hsum_eq⟩
            have hfd_cd : ContDiffAt ℝ (k' + 1 : ℕ)
                (fderiv ℝ (fun z => B (f₁ z) (f₂ z))) x :=
              (hcd.fderiv_of_isOpen hO_I (by norm_cast)).contDiffAt (hO_I.mem_nhds hx)
            have hev_val : ev (Dk x) = Dk x (fun r => b_E (α r.castSucc)) := rfl
            dsimp only
            rw [hev_val, hDk_eq x hx, (hev.iteratedFDeriv ℝ (k' + 1)).self_of_nhds,
              (ContinuousLinearMap.apply ℝ G w).iteratedFDeriv_comp_left hfd_cd le_rfl]
            simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
              ContinuousLinearMap.apply_apply]
            symm
            rw [iteratedFDeriv_succ_apply_right]
            rfl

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
    (realSmulCLM (FormFiber n p q))
    (ckInterClosureW9_of_contDiff k S.Ω Set.univ hη) (hu k)

private lemma coframeCoeff_smul' {n p q : ℕ} (om : Fin n → Cn n) (c : ℂ) (f : FormFiber n p q) :
    C83.W9.coframeCoeff om (c • f) = c • C83.W9.coframeCoeff om f := by
  unfold C83.W9.coframeCoeff
  exact C87.frameCoeff_smul _ c f

private lemma vanishesNormalAt_smul' {n p q : ℕ} {S : C83.W9.Setting n} {z : Cn n}
    (c : ℂ) {f : FormFiber n p q} (hf : C83.W9.VanishesNormalAt S z f) :
    C83.W9.VanishesNormalAt S z (c • f) := by
  intro om hom I J hJ
  rw [coframeCoeff_smul', FormFiber.coeff_smul, hf om hom I J hJ, mul_zero]

end SmoothCutoffCopies

section PairingHelpers

/-! Helpers for `stage_step` Step 1 (`hpair`): the chart formula for `⟨T u, w⟩_g` (adapted from
the proof of `CommutatorQ1.l2Inner_locFormTanBessel_eq`, lines 1483-1700 there, with copies of the
private `CommutatorQ1` helpers of lines 145-200), smooth chart lifts of cutoffs, the
half-space identification `ℍ = ℍ°` a.e., and chart tangential finiteness of `H^s`-localized forms
(the frame-change/chart part of `NormalRecovery.exists_chartAlphaExt`). -/

open MeasureTheory
open scoped ENNReal Topology

private lemma frameMatrix_det_ne_zero' {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc) :
    (C87.frameMatrix (fun a => sys.L a z)).det ≠ 0 :=
  (sys.orthonormal_L hz).det_frameMatrix_ne_zero

private lemma coeffIJ_ofCoeff' {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc)
    (c : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    sys.coeffIJ (sys.ofCoeff c) I J z = (c z).coeff I J := by
  change (C87.frameCoeff (fun a => sys.L a z)
    (C87.ofFrameCoeff (fun a => sys.L a z) (c z))).coeff I J = (c z).coeff I J
  rw [C87.frameCoeff_ofFrameCoeff (frameMatrix_det_ne_zero' sys hz)]

private lemma coeffIJ_ofCoeff_pqForm' {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {z : Cn n} (hz : z ∈ sys.Uc)
    (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ) (I : MultiIdx n p) (J : MultiIdx n q) :
    sys.coeffIJ (sys.ofCoeff (PQForm.ofCoeff c)) I J z = c I J z := by
  rw [coeffIJ_ofCoeff' sys hz]
  exact congrFun (PQForm.coeff_ofCoeff c I J) z

private lemma formFiber_ext_coeff' {n p q : ℕ} {f g : FormFiber n p q}
    (h : ∀ I J, f.coeff I J = g.coeff I J) : f = g := by
  ext ⟨I, J⟩
  exact h I J

private lemma ofCoeff_zero_at' {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {f : PQForm n p q} {z : Cn n} (hz : f z = 0) :
    sys.ofCoeff f z = 0 := by
  change C87.ofFrameCoeff (fun a => sys.L a z) (f z) = 0
  rw [hz]
  exact Standard.Algebra.exteriorMap_zero _ _

private lemma ofCoeff_pqForm_eq_zero_at' {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (c : MultiIdx n p → MultiIdx n q → Cn n → ℂ)
    {z : Cn n} (hc : ∀ I J, c I J z = 0) :
    sys.ofCoeff (PQForm.ofCoeff c) z = 0 := by
  refine ofCoeff_zero_at' sys (formFiber_ext_coeff' fun I J => ?_)
  change (PQForm.ofCoeff c).coeff I J z = (0 : FormFiber n p q).coeff I J
  rw [PQForm.coeff_ofCoeff, hc I J]
  rfl

private lemma coeffIJ_eq_zero_of_eq_zero {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {v : PQForm n p q} {z : Cn n} (hv : v z = 0)
    (I : MultiIdx n p) (J : MultiIdx n q) : sys.coeffIJ v I J z = 0 := by
  change (C87.frameCoeff (fun a => sys.L a z) (v z)).coeff I J = 0
  rw [hv, ← zero_smul ℂ (0 : FormFiber n p q), C87.frameCoeff_smul, zero_smul]
  simp [FormFiber.coeff]

-- copies of `NormalRecovery` private helpers (lines 8628-8664 there)
private lemma coeff_finset_sum' {n p d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → FormFiber n p d) (I : MultiIdx n p) (J : MultiIdx n d) :
    FormFiber.coeff (∑ c ∈ s, f c) I J = ∑ c ∈ s, FormFiber.coeff (f c) I J := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, FormFiber.coeff_add, ih, Finset.sum_insert ha]

private lemma formFiber_eq_sum_single' {n p d : ℕ} (v : FormFiber n p d) :
    v = ∑ c : FormIdx n p d, v c • (EuclideanSpace.single c (1 : ℂ) : FormFiber n p d) := by
  apply FormFiber.ext
  intro I J
  rw [coeff_finset_sum']
  simp only [FormFiber.coeff_smul]
  change v (I, J) = ∑ c : FormIdx n p d,
    v c * (EuclideanSpace.single c (1 : ℂ) : FormFiber n p d) (I, J)
  simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero]
  simp_rw [eq_comm (a := (I, J))]
  simp

private lemma frameCoeff_eq_sum_single' {n p d : ℕ} (L : Fin n → Cn n) (v : FormFiber n p d)
    (I : MultiIdx n p) (J : MultiIdx n d) :
    FormFiber.coeff (C87.frameCoeff L v) I J =
      ∑ c : FormIdx n p d,
        FormFiber.coeff (C87.frameCoeff L (EuclideanSpace.single c (1 : ℂ))) I J * v c := by
  have hlin : ∀ s : Finset (FormIdx n p d), ∀ f : FormIdx n p d → ℂ,
      C87.frameCoeff L (∑ c ∈ s, f c • (EuclideanSpace.single c (1 : ℂ) : FormFiber n p d)) =
        ∑ c ∈ s, f c • C87.frameCoeff L (EuclideanSpace.single c (1 : ℂ)) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp [C87.frameCoeff_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, C87.frameCoeff_add, C87.frameCoeff_smul, ih, Finset.sum_insert ha]
  conv_lhs => rw [formFiber_eq_sum_single' v, hlin]
  rw [coeff_finset_sum']
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [mul_comm]

open Classical in
/-- Chart lift `y ↦ k(y) · c(Ψ⁻¹ y)` on `Ψ(Uc)`, extended by `0`. -/
private noncomputable def chartLift {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (k : C87.ChartSpace n → ℝ) (c : Cn n → ℝ) :
    C87.ChartSpace n → ℂ :=
  fun y => if y ∈ sys.Ψ '' sys.Uc then ((k y * c (sys.Ψinv y) : ℝ) : ℂ) else 0

private lemma chartLift_props {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {k : C87.ChartSpace n → ℝ}
    (hk : ContDiffOn ℝ ∞ k (sys.Ψ '' sys.Uc)) {c : Cn n → ℝ} (hc_cd : ContDiff ℝ ∞ c)
    (hc_cs : HasCompactSupport c) (hc_sub : tsupport c ⊆ sys.Uc) :
    ContDiff ℝ ∞ (chartLift sys k c) ∧ HasCompactSupport (chartLift sys k c) := by
  classical
  have hK : IsCompact (sys.Ψ '' tsupport c) := hc_cs.isCompact.image_of_continuousOn
    (sys.smooth_Ψ.continuousOn.mono hc_sub)
  have hzero : ∀ y, y ∉ sys.Ψ '' tsupport c → chartLift sys k c y = 0 := by
    intro y hy
    unfold chartLift
    split_ifs with hyU
    · have hc0 : c (sys.Ψinv y) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => hy ⟨_, hm, ?_⟩
        rcases hyU with ⟨z, hz, rfl⟩
        rw [sys.left_inv z hz]
      simp [hc0]
    · rfl
  have hcover : sys.Ψ '' sys.Uc ∪ (sys.Ψ '' tsupport c)ᶜ = Set.univ := by
    ext y
    by_cases hy : y ∈ sys.Ψ '' tsupport c
    · simp [Set.image_mono hc_sub hy]
    · simp [hy]
  refine ⟨?_, HasCompactSupport.intro hK hzero⟩
  rw [← contDiffOn_univ, ← hcover]
  refine ((sys.isOpen_image.union hK.isClosed.isOpen_compl).contDiffOn_iff).mpr fun y hy => ?_
  rcases hy with hyU | hyK
  · have h1 : ContDiffOn ℝ ∞ (fun y => ((k y * c (sys.Ψinv y) : ℝ) : ℂ)) (sys.Ψ '' sys.Uc) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn (hk.mul (hc_cd.comp_contDiffOn sys.smooth_Ψinv))
    exact ((h1.congr fun w hw => by simp [chartLift, hw]).contDiffAt
      (sys.isOpen_image.mem_nhds hyU)).contDiffWithinAt
  · exact (((contDiffOn_const (c := (0 : ℂ))).congr fun w hw => hzero w hw).contDiffAt
      (hK.isClosed.isOpen_compl.mem_nhds hyK)).contDiffWithinAt

private lemma chartLift_eq_zero_off {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (k : C87.ChartSpace n → ℝ) {c : Cn n → ℝ}
    {y : C87.ChartSpace n} (hyH : y ∈ C83.W9.HalfSpaceOpen n)
    (hy : y ∉ sys.Ψ '' (S.Ω ∩ tsupport c)) : chartLift sys k c y = 0 := by
  classical
  unfold chartLift
  split_ifs with hyU
  · rcases hyU with ⟨z, hzUc, rfl⟩
    have hzΩ : z ∈ S.Ω := by
      rw [S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc), ← sys.last_eq_r z hzUc]
      exact hyH
    have hz_notK : z ∉ tsupport c := fun hzK => hy ⟨z, ⟨hzΩ, hzK⟩, rfl⟩
    rw [sys.left_inv z hzUc, image_eq_zero_of_notMem_tsupport hz_notK, mul_zero,
      Complex.ofReal_zero]
  · rfl

private lemma memLp_smooth_mul {n : ℕ} {b f : C87.ChartSpace n → ℂ} (hb_cd : ContDiff ℝ ∞ b)
    (hb_cs : HasCompactSupport b) {μ : Measure (C87.ChartSpace n)} (hf : MemLp f 2 μ) :
    MemLp (fun y => b y * f y) 2 μ := by
  obtain ⟨C, hC⟩ := hb_cs.exists_bound_of_continuous hb_cd.continuous
  refine MemLp.of_le_mul (c := C) hf
    (hb_cd.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)

private lemma volume_restrict_halfSpace_eq (n : ℕ) :
    (volume : Measure (C87.ChartSpace n)).restrict (C83.W9.HalfSpace n) =
      volume.restrict (C83.W9.HalfSpaceOpen n) := by
  have hsub : C83.W9.HalfSpaceOpen n ⊆ C83.W9.HalfSpace n := fun y hy => by
    have h : y.2 < 0 := hy
    change y.2 ≤ 0
    exact le_of_lt h
  have hdiff : C83.W9.HalfSpace n \ C83.W9.HalfSpaceOpen n ⊆
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ ({0} : Set ℝ) := by
    intro y hy
    have h1 : y.2 ≤ 0 := hy.1
    have h2 : ¬ y.2 < 0 := hy.2
    exact ⟨Set.mem_univ _, le_antisymm h1 (not_lt.mp h2)⟩
  have h0 : (volume : Measure (C87.ChartSpace n))
      ((Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ ({0} : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨measure_mono_null hdiff h0, ?_⟩)
  rw [Set.diff_eq_empty.mpr hsub, measure_empty]

private lemma scalarTangentialNormSq_congr_nonpos {n : ℕ} {s : ℝ} {f g : C87.ChartSpace n → ℂ}
    (h : ∀ y : C87.ChartSpace n, y.2 ≤ 0 → f y = g y) :
    C83.W9.scalarTangentialNormSq s f = C83.W9.scalarTangentialNormSq s g := by
  unfold C83.W9.scalarTangentialNormSq
  refine setLIntegral_congr_fun measurableSet_Iic fun t ht => ?_
  have : (fun x' => f (x', t)) = fun x' => g (x', t) := funext fun x' => h (x', t) ht
  rw [this]

/-- (P1) Chart formula for the `L²(dV_g)` pairing against `T = locFormTanBessel r δ m χ`:
`⟨T u, w⟩_g = ∑_a ∫_{ℍ°} Λ(χu)~_a · conj(κ̃ χ̃ · w̃_a)` (adapted from the proof of
`CommutatorQ1.l2Inner_locFormTanBessel_eq`). -/
private lemma l2Inner_locFormTanBessel_chart {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ sys.Uc) (r : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (m : ℕ) (hm : r ≤ (2 * m : ℝ)) {u w : PQForm n p q} (hu : C83.W9.MemL2Form S u)
    (hw : ∀ a : FormIdx n p q, MemLp (fun y => chartLift sys sys.tildeKappa χ y *
        C83.W9.tildeCoeff sys w a.1 a.2 y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    S.l2Inner (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) w =
      ∑ a : FormIdx n p q, ∫ y in C83.W9.HalfSpaceOpen n,
        TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y *
          starRingEnd ℂ (chartLift sys sys.tildeKappa χ y * C83.W9.tildeCoeff sys w a.1 a.2 y) := by
  classical
  let K : Set (Cn n) := tsupport χ
  have hK_comp : IsCompact K := hχ_cs.isCompact
  have hK_sub : K ⊆ sys.Uc := hχ_sub
  let v_u : PQForm n p q := fun z => (χ z : ℂ) • u z
  have hv_u_mem : C83.W9.MemL2Form S v_u :=
    W9KohnNirenberg.memL2Form_smul_continuousOn
      ((Complex.continuous_ofReal.comp hχ_cd.continuous).continuousOn) hu
  have hv_u_van : ∀ z ∈ S.Ω, z ∉ K → v_u z = 0 := fun z _ hzK => by
    simp [v_u, image_eq_zero_of_notMem_tsupport hzK]
  obtain ⟨k0, hk0, hk0'⟩ := exists_tildeKappa_lower S sys hK_comp hK_sub
  obtain ⟨htc_u, -⟩ :=
    memLp_tildeCoeff_of_compact_cutoff S sys hK_comp hK_sub hv_u_mem hv_u_van hk0 hk0'
  have htan_u : ∀ I J, MemLp (TangentialBesselOp.tanBesselL2 r δ m
      (C83.W9.tildeCoeff sys v_u I J)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun I J =>
    (memLp_tanBesselL2_halfSpace r m hm hδ (htc_u I J).1).1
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
  have hTu_van : ∀ z ∈ S.Ω, z ∉ K → Tu z = 0 := fun z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at' sys _ fun I J => ?_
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
  change S.l2Inner Tu w = _
  rw [hLHS_S₀]
  have := isAddHaar_chartSpace n
  have hch :=
    Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_complex
    (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
    sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
    (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
    (fun z => S.fiberInner z (Tu z) (w z))
  rw [C83.W9.Setting.dVg, hch]
  trans (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q,
      TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
        starRingEnd ℂ (chartLift sys sys.tildeKappa χ y * C83.W9.tildeCoeff sys w a.1 a.2 y))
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
    rw [coeffIJ_ofCoeff_pqForm' sys hz_Uc]
    simp only [hz_Uc, ↓reduceIte, hRight y hy_Uc]
    have htilde_w : starRingEnd ℂ (chartLift sys sys.tildeKappa χ y *
          C83.W9.tildeCoeff sys w a.1 a.2 y) =
        (sys.tildeKappa y : ℂ) * (χ (sys.Ψinv y) : ℂ) *
          starRingEnd ℂ (sys.coeffIJ w a.1 a.2 (sys.Ψinv y)) := by
      simp only [chartLift, C83.W9.tildeCoeff, hy_Uc, hy_le, and_self, ↓reduceIte]
      rw [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [htilde_w]
    ring
  have hint_a : ∀ a : FormIdx n p q,
      IntegrableOn (fun y =>
        TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
          starRingEnd ℂ (chartLift sys sys.tildeKappa χ y * C83.W9.tildeCoeff sys w a.1 a.2 y))
        (C83.W9.HalfSpaceOpen n) volume := fun a =>
    (htan_u a.1 a.2).integrable_mul (memLp_conj (hw a))
  have hcongr_H : (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q,
        TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
          starRingEnd ℂ (chartLift sys sys.tildeKappa χ y * C83.W9.tildeCoeff sys w a.1 a.2 y)) =
      ∫ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q,
        TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_u a.1 a.2) y *
          starRingEnd ℂ (chartLift sys sys.tildeKappa χ y * C83.W9.tildeCoeff sys w a.1 a.2 y) := by
    rw [← integral_indicator hΨ_img_meas, ← integral_indicator (measurableSet_halfSpaceOpen n)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
    · by_cases hyimg : y ∈ sys.Ψ '' S₀
      · simp [hyH, hyimg]
      · have h0 : chartLift sys sys.tildeKappa χ y = 0 :=
          chartLift_eq_zero_off sys sys.tildeKappa hyH hyimg
        simp [hyH, hyimg, h0]
    · have hy_not_img : y ∉ sys.Ψ '' S₀ := fun h => hyH (hΨ_img_S₀ h)
      simp [hyH, hy_not_img]
  rw [hcongr_H]
  exact integral_finsetSum Finset.univ fun a _ => hint_a a

/-- `H^s(ℝ^{2n})` (isotropic) membership gives the mixed space `H^{s,0}` (`s ≥ 0`). -/
private lemma memMixedChartHs_of_memChartHs {n : ℕ} {s : ℝ} (hs : 0 ≤ s)
    {A : C87.ChartSpace n → ℂ} (hA : ChartSobolev.MemChartHs s A) :
    ChartSobolev.MemMixedChartHs s 0 A := by
  classical
  unfold ChartSobolev.MemChartHs at hA
  rw [W9KohnNirenberg.memHs_iff] at hA
  obtain ⟨hF, hfin⟩ := hA
  unfold ChartSobolev.MemMixedChartHs ChartSobolev.mixedChartNormSq
  simp only [hF, ↓reduceDIte, zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.cast_zero, add_zero, pow_zero, mul_one]
  refine lt_of_le_of_lt (lintegral_mono fun η => ?_) hfin
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have h2 : ‖η‖ ^ 2 = ‖(WithLp.ofLp η).1‖ ^ 2 + ‖(WithLp.ofLp η).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 η
  have h3 : 0 ≤ ‖(WithLp.ofLp η).2‖ ^ 2 := sq_nonneg _
  exact Real.rpow_le_rpow (by positivity) (by linarith) hs

private lemma memChartHsOn_imp {n : ℕ} (Ω : Set (C87.ChartSpace n)) (s : ℝ)
    (f : C87.ChartSpace n → ℂ) (hf : ChartSobolev.MemChartHsOn Ω s f) :
    ∃ F : C87.ChartSpace n → ℂ, ChartSobolev.MemChartHs s F ∧ F =ᵐ[volume.restrict Ω] f := by
  have hmp : MeasurePreserving (ChartSobolev.chartToLp2CLE n) volume volume :=
    WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ
  have hemb : MeasurableEmbedding (ChartSobolev.chartToLp2CLE n) :=
    (ChartSobolev.chartToLp2CLE n).toHomeomorph.measurableEmbedding
  have hmp_restr : MeasurePreserving (ChartSobolev.chartToLp2CLE n)
      (volume.restrict Ω) (volume.restrict (ChartSobolev.chartToLp2CLE n '' Ω)) :=
    hmp.restrict_image_emb hemb Ω
  obtain ⟨FLp, hFLp, hFeq⟩ := hf
  refine ⟨fun y => FLp (ChartSobolev.chartToLp2CLE n y), ?_, ?_⟩
  · have heq : (fun p : ChartSobolev.ChartLp2 n =>
        FLp (ChartSobolev.chartToLp2CLE n (WithLp.ofLp p))) = FLp := rfl
    unfold ChartSobolev.MemChartHs
    rwa [heq]
  · have hcomp := hmp_restr.quasiMeasurePreserving.ae_eq_comp hFeq
    filter_upwards [hcomp] with y hy
    exact hy

open Classical in
private lemma contDiff_mask {n : ℕ} {O : Set (Cn n)} (hO : IsOpen O) {g : Cn n → ℂ}
    (hg : ContDiffOn ℝ ∞ g O) {χ₀ : Cn n → ℝ} (hχ₀_cd : ContDiff ℝ ∞ χ₀)
    (hχ₀_cs : HasCompactSupport χ₀) (hχ₀_sub : tsupport χ₀ ⊆ O) :
    ContDiff ℝ ∞ (fun z => if z ∈ O then (χ₀ z : ℂ) * g z else 0) ∧
      HasCompactSupport (fun z => if z ∈ O then (χ₀ z : ℂ) * g z else 0) := by
  have hzero : ∀ z, z ∉ tsupport χ₀ → (if z ∈ O then (χ₀ z : ℂ) * g z else 0) = 0 := by
    intro z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hcover : O ∪ (tsupport χ₀)ᶜ = Set.univ := by
    ext z
    by_cases hz : z ∈ tsupport χ₀
    · simp [hχ₀_sub hz]
    · simp [hz]
  refine ⟨?_, HasCompactSupport.intro hχ₀_cs hzero⟩
  rw [← contDiffOn_univ, ← hcover]
  refine ((hO.union (isClosed_tsupport χ₀).isOpen_compl).contDiffOn_iff).mpr fun z hz => ?_
  rcases hz with hzO | hzK
  · have h1 : ContDiffOn ℝ ∞ (fun z => (χ₀ z : ℂ) * g z) O :=
      (Complex.ofRealCLM.contDiff.comp hχ₀_cd).contDiffOn.mul hg
    exact ((h1.congr fun w hw => by simp [hw]).contDiffAt (hO.mem_nhds hzO)).contDiffWithinAt
  · exact (((contDiffOn_const (c := (0 : ℂ))).congr fun w hw => hzero w hw).contDiffAt
      ((isClosed_tsupport χ₀).isOpen_compl.mem_nhds hzK)).contDiffWithinAt

/-- (P5) Chart tangential finiteness of an `H^s`-localized form: if `ψ α ∈ H^s(Ω)` for all test
functions `ψ` on `V ⊆ Uc`, then `|||(χ α)~_a|||_s < ∞` for every cutoff `χ` with
`tsupport χ ⊆ V`. -/
private lemma tangential_lt_top_of_memHs {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {V : Set (Cn n)} (hV : IsOpen V) (hV_sub : V ⊆ sys.Uc)
    {s : ℝ} (hs : 0 ≤ s) {α : PQForm n p q} (hα : C83.W9.MemL2Form S α)
    (hα_loc : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => ψ z • α z))
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ V) (a : FormIdx n p q) :
    C83.W9.scalarTangentialNormSq s
      (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • α z) a.1 a.2) < ⊤ := by
  classical
  obtain ⟨χ₀, hχ₀_cd, hχ₀_cs, hχ₀_ts, -, hχ₀_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hχ_cs hV hχ_sub
  have hvHs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => (χ z : ℂ) • α z) :=
    hα_loc (fun z => (χ z : ℂ)) ⟨Complex.ofRealCLM.contDiff.comp hχ_cd,
      hχ_cs.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero χ).trans hχ_sub⟩
  have hM : ∀ c : FormIdx n p q, ContDiffOn ℝ ∞
      (fun z => FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z)
        (EuclideanSpace.single c (1 : ℂ))) a.1 a.2) sys.Uc := fun c =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp
      (C87.contDiffOn_formFrameCoeff (L := sys.L) (fun b => sys.smooth_L b)
        contDiffOn_const) (a.1, a.2)
  have hsum : W9KohnNirenberg.MemHsOn S.Ω s (fun z => ∑ c : FormIdx n p q,
      (if z ∈ sys.Uc then (χ₀ z : ℂ) * FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z)
        (EuclideanSpace.single c (1 : ℂ))) a.1 a.2 else 0) *
        PQForm.coeff (fun z => (χ z : ℂ) • α z) c.1 c.2 z) := by
    have hrec : ∀ s₀ : Finset (FormIdx n p q), W9KohnNirenberg.MemHsOn S.Ω s (fun z =>
        ∑ c ∈ s₀, (if z ∈ sys.Uc then (χ₀ z : ℂ) * FormFiber.coeff
          (C87.frameCoeff (fun b => sys.L b z) (EuclideanSpace.single c (1 : ℂ))) a.1 a.2
            else 0) * PQForm.coeff (fun z => (χ z : ℂ) • α z) c.1 c.2 z) := fun s₀ => by
      induction s₀ using Finset.induction_on with
      | empty => exact W9KohnNirenberg.memHsOn_zero S.Ω s
      | @insert c s₀ hc ih =>
        simp only [Finset.sum_insert hc]
        have hm := contDiff_mask sys.isOpen_Uc (hM c) hχ₀_cd hχ₀_cs (hχ₀_ts.trans hV_sub)
        exact W9KohnNirenberg.memHsOn_add
          (ChartSobolev.memHsOn_mul_cutoff hs hm.1 hm.2 (hvHs c.1 c.2)) ih
    exact hrec Finset.univ
  have hcoef : W9KohnNirenberg.MemHsOn S.Ω s (fun z =>
      (χ₀ z : ℂ) * sys.coeffIJ (fun z => (χ z : ℂ) • α z) a.1 a.2 z) := by
    refine (W9KohnNirenberg.memHsOn_congr_ae (Filter.Eventually.of_forall fun z => ?_)).mp hsum
    change _ = (χ₀ z : ℂ) * FormFiber.coeff (C87.frameCoeff (fun b => sys.L b z)
      ((χ z : ℂ) • α z)) a.1 a.2
    rw [frameCoeff_eq_sum_single' (fun b => sys.L b z) ((χ z : ℂ) • α z) a.1 a.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hc : PQForm.coeff (fun z => (χ z : ℂ) • α z) c.1 c.2 z = ((χ z : ℂ) • α z) c := rfl
    rw [hc]
    by_cases hz : z ∈ sys.Uc
    · rw [if_pos hz]
      ring
    · have h0 : χ₀ z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hV_sub (hχ₀_ts hm))
      rw [if_neg hz, h0, Complex.ofReal_zero]
      ring
  have hchart := (ChartSobolev.memHsOn_chart_equiv sys hV hV_sub hχ₀_cd hχ₀_cs hχ₀_ts hs
    (fun z => sys.coeffIJ (fun z => (χ z : ℂ) • α z) a.1 a.2 z)).1.mp hcoef
  obtain ⟨A₀, hA₀, hA₀_ae⟩ := memChartHsOn_imp (C83.W9.HalfSpaceOpen n) s _ hchart
  have hcz : ∀ z, z ∉ tsupport χ → sys.coeffIJ (fun z => (χ z : ℂ) • α z) a.1 a.2 z = 0 :=
    fun z hz => coeffIJ_eq_zero_of_eq_zero sys
      (by simp [image_eq_zero_of_notMem_tsupport hz]) _ _
  have hpb : ∀ y : C87.ChartSpace n, y.2 ≤ 0 →
      ChartSobolev.pullbackChart sys V
        (fun z => (χ₀ z : ℂ) * sys.coeffIJ (fun z => (χ z : ℂ) • α z) a.1 a.2 z) y =
        C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • α z) a.1 a.2 y := by
    intro y hy
    unfold ChartSobolev.pullbackChart C83.W9.tildeCoeff
    dsimp only
    by_cases hyV : y ∈ sys.Ψ '' V
    · have hyU : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hV_sub hyV
      rw [if_pos hyV, if_pos ⟨hyU, hy⟩]
      by_cases hK : sys.Ψinv y ∈ tsupport χ
      · rw [hχ₀_one _ hK, Complex.ofReal_one, one_mul]
      · rw [hcz _ hK, mul_zero]
    · rw [if_neg hyV]
      split_ifs with h
      · refine (hcz _ fun hK => hyV ⟨_, hχ_sub hK, ?_⟩).symm
        rcases h.1 with ⟨z, hz, rfl⟩
        rw [sys.left_inv z hz]
      · rfl
  obtain ⟨Kα, -, hKα⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχ_cd hχ_cs (hχ_sub.trans hV_sub)
  have htc_meas : AEStronglyMeasurable
      (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • α z) a.1 a.2)
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    ((hKα α hα).1 a.1 a.2).1.aestronglyMeasurable
  have hpb_meas : AEStronglyMeasurable (ChartSobolev.pullbackChart sys V
      (fun z => (χ₀ z : ℂ) * sys.coeffIJ (fun z => (χ z : ℂ) • α z) a.1 a.2 z))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    htc_meas.congr (ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n) fun y hy =>
      (hpb y (le_of_lt hy)).symm)
  have htan := (ChartSobolev.memMixedHalfSpaceHs_zero_iff_tan hs hpb_meas).mp
    ⟨A₀, memMixedChartHs_of_memChartHs hs hA₀, hA₀_ae⟩
  rwa [scalarTangentialNormSq_congr_nonpos hpb] at htan

end PairingHelpers

section TriangleCopies

/-! Copies of private helpers of `Catlin.C83.W9` (`C83/W9c/MultRho.lean`): the triangle inequality
for the scalar tangential norm on `L²(H)`. -/

open C83.W9
open scoped ENNReal

private theorem dbarMeasure_eq_dbarMeasureE_cp (d : ℕ) :
    C83.W9.dbarMeasure d = Catlin.Cited.dbarMeasureE (C87.TangentialSpace d) := by
  unfold C83.W9.dbarMeasure Catlin.Cited.dbarMeasureE
  rw [finrank_euclideanSpace_fin]

private theorem fourierHatL2_ae_eq_fourierHatL2Isom_cp {d : ℕ} (u : C87.L2Rd d) :
    fourierHatL2 u =ᵐ[MeasureTheory.volume]
      (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) u :
        C87.TangentialSpace d → ℂ) := by
  have h1 := Catlin.Standard.FourierSobolev.fourier_c87_ae_eq u
  have h2 := Catlin.Standard.FourierSobolev.dilationToDbarL2_ae_volume
    (E := C87.TangentialSpace d) (FourierTransform.fourier u)
  filter_upwards [h1, h2] with ξ hξ1 hξ2
  have h3 : (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) u :
      C87.TangentialSpace d → ℂ) ξ =
      (Catlin.Standard.FourierSobolev.dilationToDbarL2 (C87.TangentialSpace d)
        (FourierTransform.fourier u) : C87.TangentialSpace d → ℂ) ξ := rfl
  rw [h3, hξ2]
  unfold fourierHatL2
  rw [hξ1, ← mul_assoc]
  have hcancel : ((Real.sqrt (2 * Real.pi) : ℂ) ^ d) * (C87.fourierScale d : ℂ) = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
    unfold C87.fourierScale
    rw [← mul_pow, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity)), one_pow,
      Complex.ofReal_one]
  rw [hcancel, one_mul]

private theorem sliceTangentialNormSq_eq_lintegral_isom_cp {d : ℕ} (r : ℝ)
    {g : C87.TangentialSpace d → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    sliceTangentialNormSq r g =
      ∫⁻ ξ : C87.TangentialSpace d,
        (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ)) *
          ‖(Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) (hg.toLp g) :
            C87.TangentialSpace d → ℂ) ξ‖ₑ) ^ (2 : ℝ)
        ∂(C83.W9.dbarMeasure d) := by
  classical
  simp only [sliceTangentialNormSq, hg, ↓reduceDIte]
  rw [dbarMeasure_eq_dbarMeasureE_cp d]
  have hae : fourierHatL2 (hg.toLp g) =ᵐ[Catlin.Cited.dbarMeasureE (C87.TangentialSpace d)]
      (Catlin.Cited.fourierHatL2Isom (C87.TangentialSpace d) (hg.toLp g) :
        C87.TangentialSpace d → ℂ) :=
    Catlin.Standard.FourierSobolev.ae_eq_dbarMeasureE_iff.mpr
      (fourierHatL2_ae_eq_fourierHatL2Isom_cp (hg.toLp g))
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [hae] with ξ hξ
  rw [hξ]
  have harg : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ) := by positivity
  rw [← ofReal_norm, ← ENNReal.ofReal_mul harg, ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity)]
  congr 1
  rw [mul_pow, ← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (r / 2 : ℝ)) 2,
    ← Real.rpow_mul (by positivity)]
  congr 1
  congr 1
  ring

private theorem halfSpace_ae_slices_memLp_cp {n : ℕ} {s : ℝ} {f : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hfs : scalarTangentialNorm s f < ⊤) :
    ∃ f₀ : C87.ChartSpace n → ℂ,
      MeasureTheory.StronglyMeasurable f₀ ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))),
        (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t)) =ᵐ[MeasureTheory.volume]
          fun x' => f₀ (x', t)) ∧
      (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))),
        MeasureTheory.MemLp (fun x' : C87.TangentialSpace (2 * n - 1) => f (x', t))
          2 MeasureTheory.volume) := by
  have hset : HalfSpace n =
      (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic (0 : ℝ) := by
    ext y; simp [C87.halfSpaceClosed]
  have hμ : MeasureTheory.volume.restrict (HalfSpace n) =
      (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
        (MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))) := by
    rw [hset, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_univ]
  rw [hμ] at hf
  set ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  have hfm := hf.aestronglyMeasurable
  set f₀ := hfm.mk f
  have hff₀ : f =ᵐ[(MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod ν]
      f₀ := hfm.ae_eq_mk
  have hswap : (fun p : ℝ × C87.TangentialSpace (2 * n - 1) => f p.swap) =ᵐ[ν.prod MeasureTheory.volume]
      fun p => f₀ p.swap :=
    (MeasureTheory.Measure.measurePreserving_swap (μ := ν)
      (ν := (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))))).quasiMeasurePreserving.ae_eq_comp
      hff₀
  have hslices : ∀ᵐ t ∂ν, (fun x' => f (x', t)) =ᵐ[MeasureTheory.volume] fun x' => f₀ (x', t) :=
    MeasureTheory.Measure.ae_ae_eq_curry_of_prod hswap
  have hsq : scalarTangentialNormSq s f < ⊤ := by
    rw [← sq_scalarTangentialNorm s f]
    exact ENNReal.pow_lt_top hfs
  have hF₀m :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq
      (d := 2 * n - 1) s hfm.stronglyMeasurable_mk
  have hint : ∫⁻ t, sliceTangentialNormSq s (fun x' => f₀ (x', t)) ∂ν < ⊤ := by
    have heq : ∫⁻ t, sliceTangentialNormSq s (fun x' => f₀ (x', t)) ∂ν =
        scalarTangentialNormSq s f := by
      unfold scalarTangentialNormSq
      refine MeasureTheory.lintegral_congr_ae ?_
      filter_upwards [hslices] with t ht
      exact (Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae
        s ht).symm
    rw [heq]
    exact hsq
  have hfin : ∀ᵐ t ∂ν, sliceTangentialNormSq s (fun x' => f (x', t)) < ⊤ := by
    filter_upwards [MeasureTheory.ae_lt_top hF₀m hint.ne, hslices] with t ht hts
    rwa [Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae s hts]
  have hmem : ∀ᵐ t ∂ν, MeasureTheory.MemLp (fun x' => f (x', t)) 2 MeasureTheory.volume := by
    filter_upwards [hfin] with t ht
    by_contra hnot
    simp [sliceTangentialNormSq, hnot] at ht
  exact ⟨f₀, hfm.stronglyMeasurable_mk, hslices, hmem⟩

private theorem sliceTangentialNormSq_add_le_cp {d : ℕ} (s : ℝ)
    {g₁ g₂ : C87.TangentialSpace d → ℂ}
    (hg₁ : MeasureTheory.MemLp g₁ 2 MeasureTheory.volume)
    (hg₂ : MeasureTheory.MemLp g₂ 2 MeasureTheory.volume) :
    (sliceTangentialNormSq s (fun x' => g₁ x' + g₂ x')) ^ (1 / 2 : ℝ) ≤
      (sliceTangentialNormSq s g₁) ^ (1 / 2 : ℝ) + (sliceTangentialNormSq s g₂) ^ (1 / 2 : ℝ) := by
  have hg₁₂ : MeasureTheory.MemLp (fun x' => g₁ x' + g₂ x') 2 MeasureTheory.volume :=
    hg₁.add hg₂
  have htoLp : hg₁₂.toLp (fun x' => g₁ x' + g₂ x') = hg₁.toLp g₁ + hg₂.toLp g₂ := by
    apply MeasureTheory.Lp.ext
    filter_upwards [hg₁₂.coeFn_toLp, MeasureTheory.Lp.coeFn_add (hg₁.toLp g₁) (hg₂.toLp g₂),
      hg₁.coeFn_toLp, hg₂.coeFn_toLp] with x' h12 hadd h1 h2
    rw [h12, hadd, Pi.add_apply, h1, h2]
  let E := C87.TangentialSpace d
  let G₁ : E → ℂ := (Catlin.Cited.fourierHatL2Isom E (hg₁.toLp g₁) : E → ℂ)
  let G₂ : E → ℂ := (Catlin.Cited.fourierHatL2Isom E (hg₂.toLp g₂) : E → ℂ)
  let G₁₂ : E → ℂ := (Catlin.Cited.fourierHatL2Isom E (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : E → ℂ)
  have hG_add : G₁₂ =ᵐ[Catlin.Cited.dbarMeasureE E] fun ξ => G₁ ξ + G₂ ξ := by
    have h_eq : Catlin.Cited.fourierHatL2Isom E (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) =
        Catlin.Cited.fourierHatL2Isom E (hg₁.toLp g₁) +
          Catlin.Cited.fourierHatL2Isom E (hg₂.toLp g₂) := by
      rw [htoLp, map_add]
    filter_upwards [MeasureTheory.Lp.coeFn_add
      (Catlin.Cited.fourierHatL2Isom E (hg₁.toLp g₁))
      (Catlin.Cited.fourierHatL2Isom E (hg₂.toLp g₂))] with ξ hξ
    change ((Catlin.Cited.fourierHatL2Isom E (hg₁₂.toLp (fun x' => g₁ x' + g₂ x')) : E → ℂ) ξ) =
      G₁ ξ + G₂ ξ
    rw [h_eq]
    exact hξ
  let A₁ : E → ℝ≥0∞ := fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁ ξ‖ₑ
  let A₂ : E → ℝ≥0∞ := fun ξ => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₂ ξ‖ₑ
  have hw : Continuous fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun ξ =>
      Or.inl (by positivity : 0 < 1 + ‖ξ‖ ^ 2).ne'
  have hA₁_m : Measurable A₁ :=
    (hw.measurable.ennreal_ofReal).mul (MeasureTheory.Lp.stronglyMeasurable _).measurable.enorm
  have hA₂_m : Measurable A₂ :=
    (hw.measurable.ennreal_ofReal).mul (MeasureTheory.Lp.stronglyMeasurable _).measurable.enorm
  have hs12 := sliceTangentialNormSq_eq_lintegral_isom_cp s hg₁₂
  have hs1 := sliceTangentialNormSq_eq_lintegral_isom_cp s hg₁
  have hs2 := sliceTangentialNormSq_eq_lintegral_isom_cp s hg₂
  rw [dbarMeasure_eq_dbarMeasureE_cp d] at hs12 hs1 hs2
  rw [hs12, hs1, hs2]
  have hl_le :
      ∫⁻ ξ : E, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁₂ ξ‖ₑ) ^ (2 : ℝ)
        ∂(Catlin.Cited.dbarMeasureE E) ≤
      ∫⁻ ξ : E, (A₁ ξ + A₂ ξ) ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E) := by
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [hG_add] with ξ hξ
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    calc ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁₂ ξ‖ₑ
        = ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁ ξ + G₂ ξ‖ₑ := by rw [hξ]
      _ ≤ ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * (‖G₁ ξ‖ₑ + ‖G₂ ξ‖ₑ) := by
          gcongr; exact enorm_add_le _ _
      _ = A₁ ξ + A₂ ξ := by dsimp [A₁, A₂]; ring
  calc (∫⁻ ξ : E, (ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (s / 2 : ℝ)) * ‖G₁₂ ξ‖ₑ) ^ (2 : ℝ)
          ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ)
      ≤ (∫⁻ ξ : E, (A₁ ξ + A₂ ξ) ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hl_le (by norm_num)
    _ ≤ (∫⁻ ξ : E, A₁ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) +
          (∫⁻ ξ : E, A₂ ξ ^ (2 : ℝ) ∂(Catlin.Cited.dbarMeasureE E)) ^ (1 / 2 : ℝ) :=
        ENNReal.lintegral_Lp_add_le hA₁_m.aemeasurable hA₂_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)

private theorem scalarTangentialNorm_add_le_cp {n : ℕ} (s : ℝ) {h₁ h₂ : C87.ChartSpace n → ℂ}
    (hh₁ : MeasureTheory.MemLp h₁ 2 (MeasureTheory.volume.restrict (HalfSpace n)))
    (hh₂ : MeasureTheory.MemLp h₂ 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    scalarTangentialNorm s (fun y => h₁ y + h₂ y) ≤
      scalarTangentialNorm s h₁ + scalarTangentialNorm s h₂ := by
  by_cases htop₁ : scalarTangentialNorm s h₁ = ⊤
  · rw [htop₁, top_add]; exact le_top
  by_cases htop₂ : scalarTangentialNorm s h₂ = ⊤
  · rw [htop₂, add_top]; exact le_top
  have hlt₁ : scalarTangentialNorm s h₁ < ⊤ := lt_top_iff_ne_top.mpr htop₁
  have hlt₂ : scalarTangentialNorm s h₂ < ⊤ := lt_top_iff_ne_top.mpr htop₂
  obtain ⟨f₁, hf₁_sm, hslices₁, hmem₁⟩ := halfSpace_ae_slices_memLp_cp hh₁ hlt₁
  obtain ⟨f₂, hf₂_sm, hslices₂, hmem₂⟩ := halfSpace_ae_slices_memLp_cp hh₂ hlt₂
  let ν : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))
  have hFm₁ :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq
      (d := 2 * n - 1) s hf₁_sm
  have hFm₂ :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.measurable_sliceTangentialNormSq
      (d := 2 * n - 1) s hf₂_sm
  let U₁ : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq s (fun x' => f₁ (x', t))) ^ (1 / 2 : ℝ)
  let U₂ : ℝ → ℝ≥0∞ := fun t => (sliceTangentialNormSq s (fun x' => f₂ (x', t))) ^ (1 / 2 : ℝ)
  have hU₁_m : Measurable U₁ := hFm₁.pow_const _
  have hU₂_m : Measurable U₂ := hFm₂.pow_const _
  have hslice_le : ∀ᵐ t ∂ν,
      sliceTangentialNormSq s (fun x' => h₁ (x', t) + h₂ (x', t)) ≤ (U₁ t + U₂ t) ^ (2 : ℝ) := by
    filter_upwards [hslices₁, hslices₂, hmem₁, hmem₂] with t ht₁ ht₂ hg₁ hg₂
    have hadd_slice := sliceTangentialNormSq_add_le_cp s hg₁ hg₂
    have heq₁ : sliceTangentialNormSq s (fun x' => h₁ (x', t)) =
        sliceTangentialNormSq s (fun x' => f₁ (x', t)) :=
      Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae s ht₁
    have heq₂ : sliceTangentialNormSq s (fun x' => h₂ (x', t)) =
        sliceTangentialNormSq s (fun x' => f₂ (x', t)) :=
      Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae s ht₂
    rw [heq₁, heq₂] at hadd_slice
    have hsq := ENNReal.rpow_le_rpow hadd_slice (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  have hlin_le : scalarTangentialNormSq s (fun y => h₁ y + h₂ y) ≤
      ∫⁻ t, (U₁ t + U₂ t) ^ (2 : ℝ) ∂ν :=
    MeasureTheory.lintegral_mono_ae hslice_le
  have hmink :
      (∫⁻ t, (U₁ t + U₂ t) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) ≤
        (∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
          (∫⁻ t, U₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
    ENNReal.lintegral_Lp_add_le hU₁_m.aemeasurable hU₂_m.aemeasurable (by norm_num : (1 : ℝ) ≤ 2)
  have hU₁_eq : (∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = scalarTangentialNorm s h₁ := by
    have hfac : ∀ t, U₁ t ^ (2 : ℝ) = sliceTangentialNormSq s (fun x' => f₁ (x', t)) := by
      intro t; dsimp [U₁]; rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hfac]
    unfold scalarTangentialNorm scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hslices₁] with t ht
    exact (Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae
      s ht).symm
  have hU₂_eq : (∫⁻ t, U₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) = scalarTangentialNorm s h₂ := by
    have hfac : ∀ t, U₂ t ^ (2 : ℝ) = sliceTangentialNormSq s (fun x' => f₂ (x', t)) := by
      intro t; dsimp [U₂]; rw [← ENNReal.rpow_mul]; norm_num
    simp_rw [hfac]
    unfold scalarTangentialNorm scalarTangentialNormSq
    congr 1
    refine MeasureTheory.lintegral_congr_ae ?_
    filter_upwards [hslices₂] with t ht
    exact (Catlin.Standard.FourierSobolev.W9FourierBasicShift.sliceTangentialNormSq_congr_ae
      s ht).symm
  calc scalarTangentialNorm s (fun y => h₁ y + h₂ y)
      = (scalarTangentialNormSq s (fun y => h₁ y + h₂ y)) ^ (1 / 2 : ℝ) := rfl
    _ ≤ (∫⁻ t, (U₁ t + U₂ t) ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hlin_le (by norm_num)
    _ ≤ (∫⁻ t, U₁ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) +
          (∫⁻ t, U₂ t ^ (2 : ℝ) ∂ν) ^ (1 / 2 : ℝ) := hmink
    _ = scalarTangentialNorm s h₁ + scalarTangentialNorm s h₂ := by rw [hU₁_eq, hU₂_eq]

end TriangleCopies

section HC1Helpers

/-! Helpers for (C1) of `stage_step`. -/

open MeasureTheory
open scoped ENNReal

/-- Copy of `CommutatorSymbol.enorm_add_sq_le`. -/
private lemma enorm_add_sq_le_cp (z w : ℂ) :
    ‖z + w‖ₑ ^ 2 ≤ 2 * (‖z‖ₑ ^ 2 + ‖w‖ₑ ^ 2) := by
  have h1 : ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    have htri := norm_add_le z w
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hsq, sq_nonneg (‖z‖ - ‖w‖), norm_nonneg z, norm_nonneg w]
  have h_en := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm] at h_en
  simpa using h_en

/-- Squared triangle inequality for the scalar tangential norm on `L²(H)`. -/
private lemma scalarTangentialNormSq_add_le_two {n : ℕ} (s : ℝ) {h₁ h₂ : C87.ChartSpace n → ℂ}
    (hh₁ : MemLp h₁ 2 (volume.restrict (C83.W9.HalfSpace n)))
    (hh₂ : MemLp h₂ 2 (volume.restrict (C83.W9.HalfSpace n))) :
    C83.W9.scalarTangentialNormSq s (fun y => h₁ y + h₂ y) ≤
      2 * C83.W9.scalarTangentialNormSq s h₁ + 2 * C83.W9.scalarTangentialNormSq s h₂ := by
  have h := scalarTangentialNorm_add_le_cp s hh₁ hh₂
  have hsq := pow_le_pow_left₀ zero_le h 2
  rw [C83.W9.sq_scalarTangentialNorm] at hsq
  refine hsq.trans ?_
  have h2 := ENNReal.rpow_add_le_mul_rpow_add_rpow (C83.W9.scalarTangentialNorm s h₁)
    (C83.W9.scalarTangentialNorm s h₂) (p := 2) (by norm_num)
  rw [ENNReal.rpow_two, ENNReal.rpow_two, ENNReal.rpow_two, C83.W9.sq_scalarTangentialNorm,
    C83.W9.sq_scalarTangentialNorm] at h2
  refine h2.trans_eq ?_
  norm_num
  ring

/-- Monotonicity of the regularized energy in the order: `‖Λ^{s,δ} f‖ ≤ ‖Λ^{s',δ} f‖` for
`s ≤ s' ≤ 2m` (from the composition identity and `|||·|||_0 ≤ |||·|||_{s'-s}`). -/
private lemma lintegral_tanBesselL2_mono {n : ℕ} {s s' : ℝ} (m : ℕ) (hss : s ≤ s')
    (hs'm : s' ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {f : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2 ≤
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 s' δ m f y‖ₑ ^ 2 := by
  have hsm : s ≤ (2 * m : ℝ) := hss.trans hs'm
  have h1 := TanBesselSlice.lintegral_tanBesselL2_add_eq s 0 m hsm (by rw [add_zero]; exact hsm)
    hδ hf
  have h2 := TanBesselSlice.lintegral_tanBesselL2_add_eq s (s' - s) m hsm
    (by rw [show s + (s' - s) = s' by ring]; exact hs'm) hδ hf
  rw [add_zero] at h1
  rw [show s + (s' - s) = s' by ring] at h2
  rw [h1, h2]
  exact C83.W9.scalarTangentialNormSq_mono (by linarith) _

/-- `L²` cutoff bound for `Λ^{s,δ}`, uniform in `δ`:
`‖Λ^{s,δ}(b f)‖² ≲ ‖Λ^{s,δ} f‖² + ‖Λ^{s-1,δ} f‖² + ‖f‖²`
(`CommutatorSymbol.tanBessel_global_commutator_bound`). -/
private lemma lintegral_tanBesselL2_mul_le {n : ℕ} (s : ℝ) (m : ℕ) (hsm : s ≤ (2 * m : ℝ))
    {b : C87.ChartSpace n → ℂ} (hb_cd : ContDiff ℝ ∞ b) (hb_cs : HasCompactSupport b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ f : C87.ChartSpace n → ℂ,
      MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y‖ₑ ^ 2 ≤
        ENNReal.ofReal C *
          ((∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2) +
            (∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖TangentialBesselOp.tanBesselL2 (s - 1) δ m f y‖ₑ ^ 2) +
            (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2)) := by
  obtain ⟨Cg, hCg0, hCg⟩ :=
    CommutatorSymbol.tanBessel_global_commutator_bound s m hsm hb_cd hb_cs
  obtain ⟨Mb, hMb⟩ := hb_cs.exists_bound_of_continuous hb_cd.continuous
  have hMb0 : 0 ≤ Mb := (norm_nonneg _).trans (hMb 0)
  refine ⟨2 * Mb ^ 2 + 2 * Cg, by positivity, fun {δ} hδ f hf => ?_⟩
  have hcomm := hCg hδ f hf
  have hΛf := (memLp_tanBesselL2_halfSpace s m hsm hδ hf).1
  have hpt : ∀ y, ‖TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y‖ₑ ^ 2 ≤
      2 * (ENNReal.ofReal (Mb ^ 2) * ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2) +
      2 * ‖b y * TangentialBesselOp.tanBesselL2 s δ m f y -
          TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y‖ₑ ^ 2 := by
    intro y
    have e : TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y =
        b y * TangentialBesselOp.tanBesselL2 s δ m f y +
          -(b y * TangentialBesselOp.tanBesselL2 s δ m f y -
            TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y) := by ring
    have h2 : ‖b y * TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2 ≤
        ENNReal.ofReal (Mb ^ 2) * ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2 := by
      rw [enorm_mul, mul_pow]
      gcongr
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hMb y) 2)
    calc ‖TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y‖ₑ ^ 2
        ≤ 2 * (‖b y * TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2 +
            ‖-(b y * TangentialBesselOp.tanBesselL2 s δ m f y -
              TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y)‖ₑ ^ 2) := by
          have h := enorm_add_sq_le_cp (b y * TangentialBesselOp.tanBesselL2 s δ m f y)
            (-(b y * TangentialBesselOp.tanBesselL2 s δ m f y -
              TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y))
          rwa [← e] at h
      _ ≤ _ := by
          rw [enorm_neg, mul_add]
          gcongr
  have hmeas : AEMeasurable (fun y => 2 * (ENNReal.ofReal (Mb ^ 2) *
      ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2))
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    ((hΛf.aestronglyMeasurable.enorm.pow_const 2).const_mul _).const_mul _
  calc _ ≤ ∫⁻ y in C83.W9.HalfSpaceOpen n,
          (2 * (ENNReal.ofReal (Mb ^ 2) * ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2) +
            2 * ‖b y * TangentialBesselOp.tanBesselL2 s δ m f y -
              TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y‖ₑ ^ 2) :=
        lintegral_mono hpt
    _ = 2 * (ENNReal.ofReal (Mb ^ 2) *
            ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2) +
          2 * ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖b y * TangentialBesselOp.tanBesselL2 s δ m f y -
              TangentialBesselOp.tanBesselL2 s δ m (fun z => b z * f z) y‖ₑ ^ 2 := by
        rw [lintegral_add_left' hmeas, lintegral_const_mul' _ _ (by norm_num),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2 * (ENNReal.ofReal (Mb ^ 2) *
            ((∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2) +
              (∫⁻ y in C83.W9.HalfSpaceOpen n,
                ‖TangentialBesselOp.tanBesselL2 (s - 1) δ m f y‖ₑ ^ 2) +
              (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2))) +
          2 * (ENNReal.ofReal Cg *
            ((∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 s δ m f y‖ₑ ^ 2) +
              (∫⁻ y in C83.W9.HalfSpaceOpen n,
                ‖TangentialBesselOp.tanBesselL2 (s - 1) δ m f y‖ₑ ^ 2) +
              (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f y‖ₑ ^ 2))) := by
        gcongr
        · exact le_self_add.trans le_self_add
        · refine hcomm.trans ?_
          gcongr
          exact le_add_self
    _ = _ := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

private lemma coeffIJ_fun_smul_at {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (c : Cn n → ℂ) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (z : Cn n) :
    sys.coeffIJ (fun w => c w • u w) I J z = c z * sys.coeffIJ u I J z := by
  change (C87.frameCoeff (fun a => sys.L a z) (c z • u z)).coeff I J =
    c z * (C87.frameCoeff (fun a => sys.L a z) (u z)).coeff I J
  rw [C87.frameCoeff_smul, FormFiber.coeff_smul]

/-- `χ₁ χ₂ = χ₁` lifts to the chart cutoffs. -/
private lemma chartLift_one_mul {n : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    {χ₁ χ₂ : Cn n → ℝ} (h : ∀ z, χ₁ z * χ₂ z = χ₁ z) (y : C87.ChartSpace n) :
    chartLift sys (fun _ => (1 : ℝ)) χ₁ y * chartLift sys (fun _ => (1 : ℝ)) χ₂ y =
      chartLift sys (fun _ => (1 : ℝ)) χ₁ y := by
  classical
  unfold chartLift
  split_ifs
  · rw [← Complex.ofReal_mul, one_mul, one_mul, h]
  · simp

/-- If `χ₁ χ₂ = χ₁`, the chart components of `χ₁ u` are `χ̃₁ · (χ₂ u)~`. -/
private lemma tildeCoeff_cutoff_mul {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {χ₁ χ₂ : Cn n → ℝ} (h : ∀ z, χ₁ z * χ₂ z = χ₁ z)
    (u : PQForm n p q) (I : MultiIdx n p) (J : MultiIdx n q) :
    C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) I J =
      fun y => chartLift sys (fun _ => (1 : ℝ)) χ₁ y *
        C83.W9.tildeCoeff sys (fun z => (χ₂ z : ℂ) • u z) I J y := by
  classical
  funext y
  by_cases hy : y ∈ sys.Ψ '' sys.Uc ∧ y.2 ≤ 0
  · have e1 : C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) I J y =
        sys.coeffIJ (fun z => (χ₁ z : ℂ) • u z) I J (sys.Ψinv y) := by
      unfold C83.W9.tildeCoeff; exact if_pos hy
    have e2 : C83.W9.tildeCoeff sys (fun z => (χ₂ z : ℂ) • u z) I J y =
        sys.coeffIJ (fun z => (χ₂ z : ℂ) • u z) I J (sys.Ψinv y) := by
      unfold C83.W9.tildeCoeff; exact if_pos hy
    have e3 : chartLift sys (fun _ => (1 : ℝ)) χ₁ y = ((1 * χ₁ (sys.Ψinv y) : ℝ) : ℂ) := by
      unfold chartLift; exact if_pos hy.1
    rw [e1, e2, e3, coeffIJ_fun_smul_at sys (fun z => (χ₁ z : ℂ)),
      coeffIJ_fun_smul_at sys (fun z => (χ₂ z : ℂ)), one_mul, ← mul_assoc,
      ← Complex.ofReal_mul, h]
  · have e1 : C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) I J y = 0 := by
      unfold C83.W9.tildeCoeff; exact if_neg hy
    have e2 : C83.W9.tildeCoeff sys (fun z => (χ₂ z : ℂ) • u z) I J y = 0 := by
      unfold C83.W9.tildeCoeff; exact if_neg hy
    rw [e1, e2, mul_zero]

end HC1Helpers

section Bootstrap

open Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

/-- First component of `RegularizeElliptic.elliptic_reg_approx`: the regularized solutions lie in
`DomQ ∩ H¹` with the uniform energy bound. -/
private def RegProps {n p q : ℕ} (S : C83.W9.Setting n) (α : PQForm n p q)
    (W_reg : ℝ → PQForm n p q) : Prop :=
  ∀ {η : ℝ}, 0 < η → η ≤ 1 →
    W_reg η ∈ C83.W9.DomQ S p q ∧
    (∀ I J, W9KohnNirenberg.MemHsOn S.Ω 1 (PQForm.coeff (W_reg η) I J)) ∧
    S.Q1Diag (W_reg η) + η * gradL2NormSq S (W_reg η) ≤ S.l2NormSq α

/-- Third component of `RegularizeElliptic.elliptic_reg_approx`: the `H¹`-extended subelliptic
estimate and the uniform `Q₁^η` tangential commutator inequality. -/
private def CommProps {n p q : ℕ} (S : C83.W9.Setting n) (sys : C83.W9.AdmissibleSystem S)
    (U : Set (Cn n)) (ε Csub : ℝ) (α : PQForm n p q) (W_reg : ℝ → PQForm n p q) : Prop :=
  ∀ (χ χ₁ : Cn n → ℝ),
    ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
    ContDiff ℝ ∞ χ₁ → HasCompactSupport χ₁ → tsupport χ₁ ⊆ U →
    (∀ z ∈ tsupport χ, χ₁ z = 1) →
    ∀ {r_prev r : ℝ} (m : ℕ), 0 ≤ r_prev → r_prev ≤ r → r ≤ r_prev + ε / 2 →
      r + 2 ≤ (2 * m : ℝ) →
      ∃ C_comm : ℝ, 0 < C_comm ∧ ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
        let T := TangentialBesselOp.locFormTanBessel S sys r δ m χ
        C83.W9.tangentialNormSq sys ε (T (W_reg η)) ≤
          ENNReal.ofReal (Csub * S.Q1Diag (T (W_reg η))) ∧
        S.Q1Diag (T (W_reg η)) + η * gradL2NormSq S (T (W_reg η)) ≤
          2 * (S.l2Inner (T α) (T (W_reg η))).re +
            C_comm * (tanRegEnergy S sys (r_prev + ε) δ m χ₁ (W_reg η) +
              tanRegDbarEnergy S sys r_prev δ m χ₁ (W_reg η) +
              tanRegDbarStarEnergy S sys r_prev δ m χ₁ (W_reg η) +
              η * tanRegGradEnergy S sys r_prev δ m χ₁ (W_reg η) +
              S.Q1Diag (W_reg η) + η * gradL2NormSq S (W_reg η))

/-- Stage invariant of the bootstrap at tangential level `r` on the cutoff `χ`: the regularized
energies feeding the commutator inequality are bounded uniformly in `η ∈ (0,1]` and `δ > 0`. -/
private def StageBound {n p q : ℕ} (S : C83.W9.Setting n) (sys : C83.W9.AdmissibleSystem S)
    (W_reg : ℝ → PQForm n p q) (ε r : ℝ) (m : ℕ) (χ : Cn n → ℝ) : Prop :=
  ∃ M : ℝ, ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
    tanRegEnergy S sys (r + ε) δ m χ (W_reg η) +
      tanRegDbarEnergy S sys r δ m χ (W_reg η) +
      tanRegDbarStarEnergy S sys r δ m χ (W_reg η) +
      η * tanRegGradEnergy S sys r δ m χ (W_reg η) ≤ M

/-- `δ → 0+`: a `δ`-uniform bound on the (finite, fixed-`δ`) regularized energy of an `L²` form
gives finiteness of the tangential norms of its cut-off frame coefficients
(`tanBesselReg_bounds`, parts 1 and 2). -/
private lemma tangential_finite_of_uniform {n p q' : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {ϑ : Cn n → ℝ} (hϑ_cd : ContDiff ℝ ∞ ϑ) (hϑ_cs : HasCompactSupport ϑ)
    (hϑ_sub : tsupport ϑ ⊆ U) (m : ℕ) (u : PQForm n p q') {τ : ℝ}
    (hτm : τ + 2 ≤ (2 * m : ℝ)) (hu : C83.W9.MemL2Form S u) (B : ℝ)
    (hB : ∀ {δ : ℝ}, 0 < δ → tanRegEnergy S sys τ δ m ϑ u ≤ B) (I : MultiIdx n p)
    (J : MultiIdx n q') :
    C83.W9.scalarTangentialNormSq τ
      (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • u z) I J) < ⊤ := by
  obtain ⟨K, -, hK⟩ := tildeCoeff_cutoff_bound (p := p) S sys hϑ_cd hϑ_cs
    (hϑ_sub.trans hU_sub)
  obtain ⟨hmem, -⟩ := hK u hu
  have hbds := TangentialBesselOp.tanBesselReg_bounds (p := p) (q := q') S sys hU hU_sub
    hϑ_cd hϑ_cs hϑ_sub τ m hτm
  rw [hbds.2.1 _ (hmem I J).2]
  refine lt_of_le_of_lt (iSup₂_le fun δ hδ => ?_) (ENNReal.ofReal_lt_top (r := B))
  have hτm' : τ ≤ (2 * m : ℝ) := by linarith
  have hfac := fun a : FormIdx n p q' => tanBesselL2_halfSpace_facts hτm' hδ (hmem a.1 a.2).1
  have hfin : ∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q',
      ‖TangentialBesselOp.tanBesselL2 τ δ m
        (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 < ⊤ := by
    rw [MeasureTheory.lintegral_finset_sum' _ fun a _ => (hfac a).1]
    exact ENNReal.sum_lt_top.mpr fun a _ => (hfac a).2
  have hE := hB hδ
  unfold tanRegEnergy at hE
  have hle : ∫⁻ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q',
      ‖TangentialBesselOp.tanBesselL2 τ δ m
        (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 ≤
        ENNReal.ofReal B := by
    rw [← ENNReal.ofReal_toReal hfin.ne]
    exact ENNReal.ofReal_le_ofReal hE
  have key : ∀ g : FormIdx n p q' → ENNReal, g (I, J) ≤ ∑ a : FormIdx n p q', g a := fun g =>
    Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ (I, J))
  have hpt : ∀ y, ‖TangentialBesselOp.tanBesselL2 τ δ m
        (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • u z) I J) y‖ₑ ^ 2 ≤
      ∑ a : FormIdx n p q', ‖TangentialBesselOp.tanBesselL2 τ δ m
        (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 := fun y =>
    key (fun a => ‖TangentialBesselOp.tanBesselL2 τ δ m
        (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2)
  exact (MeasureTheory.lintegral_mono hpt).trans hle

/-- Pointwise linearity of the cut-off frame coefficients. -/
private lemma tildeCoeff_cutoff_sub {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (χ : Cn n → ℝ) (u v : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (y : C87.ChartSpace n) :
    C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • (u - v) z) I J y =
      C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) I J y -
        C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • v z) I J y := by
  unfold C83.W9.tildeCoeff
  split_ifs
  · change (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
        ((χ (sys.Ψinv y) : ℂ) • (u - v) (sys.Ψinv y))).coeff I J =
      (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
        ((χ (sys.Ψinv y) : ℂ) • u (sys.Ψinv y))).coeff I J -
      (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y))
        ((χ (sys.Ψinv y) : ℂ) • v (sys.Ψinv y))).coeff I J
    have hfsub : ∀ (L : Fin n → Cn n) (a b : FormFiber n p q),
        C87.frameCoeff L (a - b) = C87.frameCoeff L a - C87.frameCoeff L b := fun L a b => by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ b, C87.frameCoeff_add, C87.frameCoeff_smul,
        neg_one_smul, ← sub_eq_add_neg]
    rw [Pi.sub_apply, smul_sub, hfsub]
    rfl
  · simp

open MeasureTheory in
/-- Affine lower bound for the fixed-`δ` regularized energy (weak lower semicontinuity through
the symmetry of `Λ_tan^{τ, δ, m}` on the half-space): for `L²` forms `u`, `v` and `κ > 0`,
`E(u) ≤ E(v) + 2κ K ‖v - u‖² + (2κ)⁻¹ C_u`. -/
private lemma tanRegEnergy_le_of_near {n p q' : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {ϑ : Cn n → ℝ} {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ (w : PQForm n p q'), C83.W9.MemL2Form S w →
      (∀ I J, MemLp (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • w z) I J) 2
          (volume.restrict (C83.W9.HalfSpaceOpen n)) ∧
        MemLp (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • w z) I J) 2 volume) ∧
      ∑ a : FormIdx n p q', (∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • w z) a.1 a.2 y‖ₑ ^ 2) ≤
        ENNReal.ofReal (K * S.l2NormSq w))
    {τ δ : ℝ} {m : ℕ} (hτm : τ ≤ (2 * m : ℝ)) (hδ : 0 < δ)
    {u : PQForm n p q'} (hu : C83.W9.MemL2Form S u) :
    ∃ Cu : ℝ, ∀ {v : PQForm n p q'}, C83.W9.MemL2Form S v → ∀ {κ : ℝ}, 0 < κ →
      tanRegEnergy S sys τ δ m ϑ u ≤ tanRegEnergy S sys τ δ m ϑ v +
        2 * κ * (K * S.l2NormSq (v - u)) + (2 * κ)⁻¹ * Cu := by
  let f : PQForm n p q' → FormIdx n p q' → C87.ChartSpace n → ℂ := fun w a =>
    C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • w z) a.1 a.2
  let T : (C87.ChartSpace n → ℂ) → C87.ChartSpace n → ℂ :=
    TangentialBesselOp.tanBesselL2 τ δ m
  have hfm : ∀ w, C83.W9.MemL2Form S w → ∀ a,
      MemLp (f w a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun w hw a => ((hK w hw).1 a.1 a.2).1
  have hTm : ∀ g : C87.ChartSpace n → ℂ, MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      MemLp (T g) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    fun g hg => (memLp_tanBesselL2_halfSpace τ m hτm hδ hg).1
  refine ⟨∑ a : FormIdx n p q', normSqH (T (T (f u a))), fun {v} hv {κ} hκ => ?_⟩
  have hvu := W9KohnNirenberg.memL2Form_sub hv hu
  have hEu : tanRegEnergy S sys τ δ m ϑ u = ∑ a : FormIdx n p q', normSqH (T (f u a)) :=
    toReal_lintegral_sum_eq_sum_normSqH (fun a => T (f u a)) fun a => hTm _ (hfm u hu a)
  have hEv : tanRegEnergy S sys τ δ m ϑ v = ∑ a : FormIdx n p q', normSqH (T (f v a)) :=
    toReal_lintegral_sum_eq_sum_normSqH (fun a => T (f v a)) fun a => hTm _ (hfm v hv a)
  have hD : ∑ a : FormIdx n p q', normSqH (f (v - u) a) ≤ K * S.l2NormSq (v - u) := by
    have hsum := ENNReal.toReal_sum (s := Finset.univ) (f := fun a : FormIdx n p q' =>
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖f (v - u) a y‖ₑ ^ 2)
      fun a _ => (lintegral_normSq_lt_top_of_memLp (hfm _ hvu a)).ne
    change ∑ a : FormIdx n p q', (∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖f (v - u) a y‖ₑ ^ 2 ∂volume).toReal ≤ _
    rw [← hsum]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK0 (S.l2NormSq_nonneg _)) (hK _ hvu).2
  have hcomp : ∀ a : FormIdx n p q', normSqH (T (f u a)) ≤ normSqH (T (f v a)) +
      2 * κ * normSqH (f (v - u) a) + (2 * κ)⁻¹ * normSqH (T (T (f u a))) := by
    intro a
    have hfu := hfm u hu a
    have hfv := hfm v hv a
    have hD' := hfm _ hvu a
    have hG := hTm _ hfu
    have hF := hTm _ hfv
    have hH := hTm _ hG
    have hsymF := TangentialBesselOp.tanBesselL2_symm_halfSpace τ m hτm hδ hfv hG
    have hsymG := TangentialBesselOp.tanBesselL2_symm_halfSpace τ m hτm hδ hfu hG
    have hDsub : (∫ y in C83.W9.HalfSpaceOpen n, f (v - u) a y * starRingEnd ℂ (T (T (f u a)) y)) =
        (∫ y in C83.W9.HalfSpaceOpen n, f v a y * starRingEnd ℂ (T (T (f u a)) y)) -
          ∫ y in C83.W9.HalfSpaceOpen n, f u a y * starRingEnd ℂ (T (T (f u a)) y) := by
      have hi1 : Integrable (fun y => f v a y * starRingEnd ℂ (T (T (f u a)) y))
          (volume.restrict (C83.W9.HalfSpaceOpen n)) := hfv.integrable_mul hH.star
      have hi2 : Integrable (fun y => f u a y * starRingEnd ℂ (T (T (f u a)) y))
          (volume.restrict (C83.W9.HalfSpaceOpen n)) := hfu.integrable_mul hH.star
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      change C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • (v - u) z) a.1 a.2 y * _ =
        C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • v z) a.1 a.2 y * _ -
          C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • u z) a.1 a.2 y * _
      rw [tildeCoeff_cutoff_sub, sub_mul]
    have hGG : (∫ y in C83.W9.HalfSpaceOpen n, T (f u a) y * starRingEnd ℂ (T (f u a) y)).re =
        normSqH (T (f u a)) := by
      have hpt : (fun y => T (f u a) y * starRingEnd ℂ (T (f u a) y)) =
          fun y => ((‖T (f u a) y‖ ^ 2 : ℝ) : ℂ) := funext fun y => by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hpt, integral_complex_ofReal, Complex.ofReal_re, ← normSqH_eq_integral_norm_sq hG]
    have hy1 := abs_re_integral_mul_conj_le_tau hF hG (τ := 1 / 2) (by norm_num)
    have hy2 := abs_re_integral_mul_conj_le_tau hD' hH hκ
    have hre : (∫ y in C83.W9.HalfSpaceOpen n, T (f v a) y * starRingEnd ℂ (T (f u a) y)).re =
        normSqH (T (f u a)) +
          (∫ y in C83.W9.HalfSpaceOpen n, f (v - u) a y * starRingEnd ℂ (T (T (f u a)) y)).re := by
      rw [hDsub, Complex.sub_re, ← hGG]
      change (∫ y in C83.W9.HalfSpaceOpen n, TangentialBesselOp.tanBesselL2 τ δ m (f v a) y *
          starRingEnd ℂ (T (f u a) y)).re = (∫ y in C83.W9.HalfSpaceOpen n,
          TangentialBesselOp.tanBesselL2 τ δ m (f u a) y * starRingEnd ℂ (T (f u a) y)).re + _
      rw [hsymF, hsymG]
      ring
    have h4 : (4 * (1 / 2 : ℝ))⁻¹ = 1 / 2 := by norm_num
    have h2 : 2 * (4 * κ)⁻¹ = (2 * κ)⁻¹ := by field_simp; ring
    rw [h4] at hy1
    have hA := abs_le.mp hy1
    have hB := abs_le.mp hy2
    nlinarith [hA.2, hB.1, normSqH_nonneg (T (T (f u a)))]
  rw [hEu, hEv]
  calc ∑ a : FormIdx n p q', normSqH (T (f u a))
      ≤ ∑ a : FormIdx n p q', (normSqH (T (f v a)) + 2 * κ * normSqH (f (v - u) a) +
          (2 * κ)⁻¹ * normSqH (T (T (f u a)))) := Finset.sum_le_sum fun a _ => hcomp a
    _ = ∑ a : FormIdx n p q', normSqH (T (f v a)) +
          2 * κ * ∑ a : FormIdx n p q', normSqH (f (v - u) a) +
          (2 * κ)⁻¹ * ∑ a : FormIdx n p q', normSqH (T (T (f u a))) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * κ)
        linarith


/-! ### Helpers for the base-stage tangential `ε`-bound (`hEps`)

Route: density of `SmoothDomQ` in `DomQ` (`smoothDomQ_dense_in_domQ`), the subelliptic estimate on
`χ φ ∈ DpqW9 S U p q`, the cutoff bound `E(χ φ) ≤ C_χ E(φ)` for the classical energy, and the
fixed-`δ` comparison `tanRegEnergy_le_of_near`. -/

/-- Parallelogram bound `|a + b|_g² ≤ 2 |a|_g² + 2 |b|_g²` at points of `Ω`. -/
private lemma fiberNormSq_add_le_two {n p q : ℕ} (S : C83.W9.Setting n) {z : Cn n}
    (hz : z ∈ S.Ω) (a b : FormFiber n p q) :
    S.fiberNormSq z (a + b) ≤ 2 * S.fiberNormSq z a + 2 * S.fiberNormSq z b := by
  have hG := S.posDef_G z (S.sub_Nhd hz)
  have hpar : C87.fiberMetricInner (S.G z) (a + b) (a + b) +
      C87.fiberMetricInner (S.G z) (a - b) (a - b) =
      2 * C87.fiberMetricInner (S.G z) a a + 2 * C87.fiberMetricInner (S.G z) b b := by
    rw [C87.fiberMetricInner_add_left, C87.fiberMetricInner_add_right,
      C87.fiberMetricInner_add_right, C87.fiberMetricInner_sub_left,
      C87.fiberMetricInner_sub_right, C87.fiberMetricInner_sub_right]
    ring
  have hre := congrArg Complex.re hpar
  simp only [Complex.add_re, Complex.mul_re] at hre
  have hnn := C87.fiberMetricNormSq_nonneg hG (a - b)
  change (C87.fiberMetricInner (S.G z) (a + b) (a + b)).re ≤
    2 * (C87.fiberMetricInner (S.G z) a a).re + 2 * (C87.fiberMetricInner (S.G z) b b).re
  change 0 ≤ (C87.fiberMetricInner (S.G z) (a - b) (a - b)).re at hnn
  norm_num at hre
  linarith

open MeasureTheory in
/-- `‖u + w‖² ≤ 2 ‖u‖² + 2 ‖w‖²` for `L²` forms. -/
private lemma l2NormSq_add_le_two {n p q : ℕ} {S : C83.W9.Setting n} {u w : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hw : C83.W9.MemL2Form S w) :
    S.l2NormSq (u + w) ≤ 2 * S.l2NormSq u + 2 * S.l2NormSq w := by
  have huw := W9KohnNirenberg.memL2Form_add hu hw
  unfold C83.W9.Setting.l2NormSq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hu.2.const_mul 2) (hw.2.const_mul 2)]
  refine setIntegral_mono_on huw.2 ((hu.2.const_mul 2).add (hw.2.const_mul 2))
    S.isOpen_Ω.measurableSet fun z hz => ?_
  exact fiberNormSq_add_le_two S hz (u z) (w z)

/-- `Q₁(u) ≤ 2 Q₁(u - v) + 2 Q₁(v)` on `DomQ` (`1 ≤ q`). -/
private lemma Q1Diag_le_two_mul {n p q : ℕ} {S : C83.W9.Setting n} (hq1 : 1 ≤ q)
    {u v : PQForm n p q} (hu : u ∈ C83.W9.DomQ S p q) (hv : v ∈ C83.W9.DomQ S p q) :
    S.Q1Diag u ≤ 2 * S.Q1Diag (u - v) + 2 * S.Q1Diag v := by
  have hdsL2 : ∀ {w : PQForm n p q}, w ∈ C83.W9.DomQ S p q →
      C83.W9.MemL2Form S (S.dbarStar w) := fun {w} hw => by
    have hs := (C83.W9.Setting.dbarStar_spec hw.2).2.2
    rw [if_pos hq1] at hs
    exact hs.1
  have hdbL2 : ∀ {w : PQForm n p q}, w ∈ C83.W9.DomQ S p q →
      C83.W9.MemL2Form S (S.weakDbar w) := fun {w} hw =>
    (C83.W9.Setting.weakDbar_spec hw.1).2.1
  have hL2 : ∀ {w : PQForm n p q}, w ∈ C83.W9.DomQ S p q → C83.W9.MemL2Form S w :=
    fun {w} hw => (C83.W9.Setting.weakDbar_spec hw.1).1
  have h1 : S.l2NormSq (S.weakDbar u) ≤
      2 * S.l2NormSq (S.weakDbar (u - v)) + 2 * S.l2NormSq (S.weakDbar v) := by
    have := l2NormSq_add_le_two (W9KohnNirenberg.memL2Form_sub (hdbL2 hu) (hdbL2 hv)) (hdbL2 hv)
    rw [sub_add_cancel, l2NormSq_weakDbar_sub hu hv] at this
    exact this
  have h2 : S.l2NormSq (S.dbarStar u) ≤
      2 * S.l2NormSq (S.dbarStar (u - v)) + 2 * S.l2NormSq (S.dbarStar v) := by
    have := l2NormSq_add_le_two (W9KohnNirenberg.memL2Form_sub (hdsL2 hu) (hdsL2 hv)) (hdsL2 hv)
    rw [sub_add_cancel, l2NormSq_dbarStar_sub hq1 hu hv] at this
    exact this
  have h3 : S.l2NormSq u ≤ 2 * S.l2NormSq (u - v) + 2 * S.l2NormSq v := by
    have := l2NormSq_add_le_two (W9KohnNirenberg.memL2Form_sub (hL2 hu) (hL2 hv)) (hL2 hv)
    rwa [sub_add_cancel] at this
  simp only [C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag]
  linarith

/-- For globally boundary-admissible smooth forms the classical energy is `Q₁`. -/
private lemma classicalEnergy_eq_Q1Diag_of_smooth {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hqn : q ≤ n) {φ : PQForm n p q} (hφ : φ ∈ SmoothDomQ S p q) :
    S.classicalEnergy φ = S.Q1Diag φ := by
  obtain ⟨hdom, hwd, hds⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ.1 hφ.2
  have e1 : S.l2NormSq (S.dbar φ) = S.l2NormSq (S.weakDbar φ) :=
    l2NormSq_congr_ae' (W9KohnNirenberg.isWeakDbar_unique_ae hwd
      (C83.W9.Setting.weakDbar_spec hdom.1))
  have e2 : S.l2NormSq (S.vartheta φ) = S.l2NormSq (S.dbarStar φ) :=
    l2NormSq_congr_ae' (W9KohnNirenberg.isDbarStar_unique_ae hds
      (C83.W9.Setting.dbarStar_spec hdom.2))
  simp only [C83.W9.Setting.classicalEnergy, C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag, e1, e2]

/-- A smooth globally boundary-admissible form cut off by `χ` (`tsupport χ ⊆ U ⊆ Uc`) lies in
`DpqW9 S U p q`. -/
private lemma cutoff_smul_mem_dpq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    (hq1 : 1 ≤ q) (hqn : q ≤ n) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U) {φ : PQForm n p q}
    (hφ : φ ∈ SmoothDomQ S p q) :
    (fun z => (χ z : ℂ) • φ z) ∈ C83.W9.DpqW9 S U p q := by
  refine ⟨hq1, hqn, smoothOnClosureW9_smul_real S hχ_cd hφ.1,
    ⟨tsupport χ ∩ closure S.Ω, hχ_cs.isCompact.inter_right isClosed_closure,
      fun z hz => ⟨hχ_sub hz.1, hz.2⟩, fun z hzc hzK => ?_⟩, fun z hz => ?_⟩
  · have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hzK ⟨h, hzc⟩
    simp [hχ0]
  · have hzUc := hU_sub hz.2
    exact vanishesNormalAt_smul' (χ z : ℂ)
      ((BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz.1
        (sys.Uc_sub_Nhd hzUc) (sys.Uc_sub_Vr hzUc) (φ z)).mp (hφ.2 z hz.1))

/-- Locality of `∂̄` at interior points (copy of the private `EpsLeOne` helper). -/
private lemma dbar_congr_of_eventuallyEq' {n p q : ℕ} (S : C83.W9.Setting n)
    {u₁ u₂ : PQForm n p q} {z : Cn n} (hzΩ : z ∈ S.Ω) (hev : u₁ =ᶠ[nhds z] u₂) :
    S.dbar u₁ z = S.dbar u₂ z := by
  rw [S.dbar_eq_dbarCoord_of_mem_open u₁ hzΩ, S.dbar_eq_dbarCoord_of_mem_open u₂ hzΩ]
  apply FormFiber.ext
  intro I L
  change PQForm.coeff (C87.dbarCoord u₁) I L z = PQForm.coeff (C87.dbarCoord u₂) I L z
  rw [C87.dbarCoord_coeff, C87.dbarCoord_coeff]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact dzbar_congr_of_eventuallyEq (hev.mono fun w hw => by simp [PQForm.coeff, hw]) k.1

/-- Locality of `ϑ` at interior points (copy of the private `EpsLeOne` helper). -/
private lemma vartheta_congr_of_eventuallyEq' {n p q : ℕ} (S : C83.W9.Setting n)
    {u₁ u₂ : PQForm n p q} {z : Cn n} (hzΩ : z ∈ S.Ω) (hev : u₁ =ᶠ[nhds z] u₂) :
    S.vartheta u₁ z = S.vartheta u₂ z := by
  have hinner : (FormFiber.ofCoeff fun I K =>
      -koszulSign p * ∑ k : Fin n,
        C83.W9.dzLim S.Ω k (PQForm.prependBar (fun w => (S.kappa w : ℂ) •
          C83.W9.metricSharp (S.G w) (u₁ w)) I k K) z : FormFiber n p (q - 1)) =
      FormFiber.ofCoeff fun I K =>
      -koszulSign p * ∑ k : Fin n,
        C83.W9.dzLim S.Ω k (PQForm.prependBar (fun w => (S.kappa w : ℂ) •
          C83.W9.metricSharp (S.G w) (u₂ w)) I k K) z := by
    apply FormFiber.ext
    intro I K
    simp only [FormFiber.coeff_ofCoeff]
    refine congrArg (-koszulSign p * ·) (Finset.sum_congr rfl fun k _ => ?_)
    rw [C83.W9.dzLim_eq_of_mem_open S.isOpen_Ω k _ hzΩ,
      C83.W9.dzLim_eq_of_mem_open S.isOpen_Ω k _ hzΩ]
    exact dz_congr_of_eventuallyEq (hev.mono fun w hw => by
      simp only [PQForm.prependBar_apply, hw]) k
  unfold C83.W9.Setting.vartheta
  rw [hinner]

/-- A form smooth up to the boundary agrees near an interior point with a globally smooth form. -/
private lemma exists_smooth_local_extension {n p q : ℕ} (S : C83.W9.Setting n)
    {φ : PQForm n p q} (hφ : C83.W9.SmoothOnClosureW9 S.Ω φ) {z : Cn n} (hz : z ∈ S.Ω) :
    ∃ φ' : PQForm n p q, ContDiff ℝ ∞ φ' ∧ φ' =ᶠ[nhds z] φ := by
  obtain ⟨ψ, hψ_cd, -, hψ_sub, -, V, hV, hzV, hψ1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff isCompact_singleton S.isOpen_Ω
      (Set.singleton_subset_iff.mpr hz)
  have hφΩ : ContDiffOn ℝ ∞ φ S.Ω := by
    have := C83.W9.SmoothUpToBoundaryW9.contDiffOn_inter hφ
    rwa [Set.univ_inter] at this
  have hψc : ContDiff ℝ ∞ (fun w => (ψ w : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ_cd
  refine ⟨fun w => (ψ w : ℂ) • φ w, ?_, ?_⟩
  · refine contDiff_iff_contDiffAt.mpr fun w => ?_
    by_cases hw : w ∈ S.Ω
    · exact (hψc.contDiffOn.smul hφΩ).contDiffAt (S.isOpen_Ω.mem_nhds hw)
    · have hw' : w ∉ tsupport ψ := fun h => hw (hψ_sub h)
      have hev : (fun w => (ψ w : ℂ) • φ w) =ᶠ[nhds w] fun _ => (0 : FormFiber n p q) := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hw'] with x hx
        simp [image_eq_zero_of_notMem_tsupport hx]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · filter_upwards [hV.mem_nhds (hzV (Set.mem_singleton z))] with x hx
    simp [hψ1 x hx]

/-- Pointwise Leibniz-type bound `|c a + D|² ≤ 2 c² |a|² + 2 N L² |f|²` from `|D| ≤ √N L |f|`. -/
private lemma fiberNormSq_leibniz_bound {n p q : ℕ} (S : C83.W9.Setting n) {z : Cn n}
    (hz : z ∈ S.Ω) (c : ℝ) (a D : FormFiber n p q) {p' q' : ℕ} (f : FormFiber n p' q')
    {N L : ℝ} (hN : 0 ≤ N) (hL : 0 ≤ L)
    (hD : S.fiberNorm z D ≤ Real.sqrt N * L * S.fiberNorm z f) :
    S.fiberNormSq z ((c : ℂ) • a + D) ≤
      2 * c ^ 2 * S.fiberNormSq z a + 2 * (N * L ^ 2) * S.fiberNormSq z f := by
  have hG := S.posDef_G z (S.sub_Nhd hz)
  have h1 := fiberNormSq_add_le_two S hz ((c : ℂ) • a) D
  rw [fiberNormSq_real_smul'] at h1
  have hDn : 0 ≤ S.fiberNorm z D := Real.sqrt_nonneg _
  have hsqD : S.fiberNormSq z D = S.fiberNorm z D ^ 2 :=
    (Real.sq_sqrt (C87.fiberMetricNormSq_nonneg hG D)).symm
  have hsqf : S.fiberNorm z f ^ 2 = S.fiberNormSq z f :=
    Real.sq_sqrt (C87.fiberMetricNormSq_nonneg hG f)
  have h2 : S.fiberNormSq z D ≤ N * L ^ 2 * S.fiberNormSq z f := by
    rw [hsqD]
    calc S.fiberNorm z D ^ 2 ≤ (Real.sqrt N * L * S.fiberNorm z f) ^ 2 :=
          pow_le_pow_left₀ hDn hD 2
      _ = N * L ^ 2 * S.fiberNorm z f ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hN]
      _ = N * L ^ 2 * S.fiberNormSq z f := by rw [hsqf]
  linarith

open MeasureTheory in
/-- Integrating a pointwise bound on `Ω`. -/
private lemma l2NormSq_le_of_pointwise {n p q₁ q₂ : ℕ} {S : C83.W9.Setting n}
    {u v : PQForm n p q₁} {w : PQForm n p q₂} (hv : C83.W9.MemL2Form S v)
    (hw : C83.W9.MemL2Form S w) {a b : ℝ}
    (h : ∀ z ∈ S.Ω, S.fiberNormSq z (u z) ≤
      a * S.fiberNormSq z (v z) + b * S.fiberNormSq z (w z)) :
    S.l2NormSq u ≤ a * S.l2NormSq v + b * S.l2NormSq w := by
  unfold C83.W9.Setting.l2NormSq
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hv.2.const_mul a) (hw.2.const_mul b)]
  refine integral_mono_of_nonneg ?_ ((hv.2.const_mul a).add (hw.2.const_mul b)) ?_
  · filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    simp only [Pi.zero_apply]
    exact C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz)) _
  · filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    exact h z hz

/-- Cutoff bound for the classical energy of smooth boundary-admissible forms:
`E(χ φ) ≤ C_χ E(φ)` (Leibniz rule `C83.W9.leibniz` on `tsupport χ`, locality elsewhere). -/
private lemma classicalEnergy_cutoff_le {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ)
    (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ φ ∈ SmoothDomQ S p q,
      S.classicalEnergy (fun z => (χ z : ℂ) • φ z) ≤ C * S.classicalEnergy φ := by
  have hχc : ContDiff ℝ ∞ (cplx χ) := Complex.ofRealCLM.contDiff.comp hχ_cd
  have hfd : Continuous (fderiv ℝ (cplx χ)) := hχc.continuous_fderiv (by simp)
  have hcontL : ∀ j : Fin n,
      ContinuousOn (fun z => (sys.L j).apply (cplx χ) z) sys.Uc := by
    intro j
    have hL := (sys.smooth_L j).continuousOn
    have heq : (fun z => (sys.L j).apply (cplx χ) z) = fun z => (1 / 2 : ℂ) *
        (fderiv ℝ (cplx χ) z (sys.L j z) -
          Complex.I * fderiv ℝ (cplx χ) z (Complex.I • sys.L j z)) :=
      funext fun z => by rw [VField.apply_eq_dzDir]; rfl
    rw [heq]
    exact continuousOn_const.mul ((hfd.continuousOn.clm_apply hL).sub
      (continuousOn_const.mul (hfd.continuousOn.clm_apply (hL.const_smul Complex.I))))
  have hg : ContinuousOn (fun z => ∑ j : Fin n, ‖(sys.L j).apply (cplx χ) z‖ ^ 2) sys.Uc :=
    continuousOn_finsetSum _ fun j _ => ((hcontL j).norm).pow 2
  obtain ⟨B, hB⟩ := hχ_cs.isCompact.exists_bound_of_continuousOn
    (hg.mono (hχ_sub.trans hU_sub))
  obtain ⟨Mχ, hMχ⟩ := hχ_cs.exists_bound_of_continuous hχ_cd.continuous
  have hbd : ∀ z, |χ z| ≤ Mχ := fun z => by simpa [Real.norm_eq_abs] using hMχ z
  set B' : ℝ := max B 0 with hB'
  have hB'0 : 0 ≤ B' := le_max_right _ _
  have hNL : ∀ z ∈ tsupport χ,
      Real.sqrt (∑ j : Fin n, ‖(sys.L j).apply (cplx χ) z‖ ^ 2) ^ 2 ≤ B' := by
    intro z hz
    have hs0 : 0 ≤ ∑ j : Fin n, ‖(sys.L j).apply (cplx χ) z‖ ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [Real.sq_sqrt hs0]
    have := hB z hz
    rw [Real.norm_of_nonneg hs0] at this
    exact this.trans (le_max_left _ _)
  have hχsq : ∀ z, χ z ^ 2 ≤ Mχ ^ 2 := fun z => by
    nlinarith [abs_nonneg (χ z), hbd z, sq_abs (χ z)]
  have hleib := C83.W9.leibniz S sys ⟨hp, hqn⟩ χ hχ_cd.contDiffOn
  refine ⟨2 * Mχ ^ 2 + 2 * ((n : ℝ) * B') + 2 * ((q : ℝ) * B') + Mχ ^ 2, by positivity,
    fun φ hφ => ?_⟩
  obtain ⟨-, hwd, hds⟩ :=
    BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ.1 hφ.2
  have hφL2 : C83.W9.MemL2Form S φ := hwd.1
  have hdL2 : C83.W9.MemL2Form S (S.dbar φ) := hwd.2.1
  have hvL2 : C83.W9.MemL2Form S (S.vartheta φ) := by
    have h := hds.2.2
    rw [if_pos hq1] at h
    exact h.1
  have hpt : ∀ z ∈ S.Ω,
      S.fiberNormSq z (S.dbar (fun w => (χ w : ℂ) • φ w) z) ≤
        2 * Mχ ^ 2 * S.fiberNormSq z (S.dbar φ z) +
          2 * ((n : ℝ) * B') * S.fiberNormSq z (φ z) ∧
      S.fiberNormSq z (S.vartheta (fun w => (χ w : ℂ) • φ w) z) ≤
        2 * Mχ ^ 2 * S.fiberNormSq z (S.vartheta φ z) +
          2 * ((q : ℝ) * B') * S.fiberNormSq z (φ z) := by
    intro z hz
    have hG := S.posDef_G z (S.sub_Nhd hz)
    have hφn := C87.fiberMetricNormSq_nonneg hG (φ z)
    have hdn := C87.fiberMetricNormSq_nonneg hG (S.dbar φ z)
    have hvn := C87.fiberMetricNormSq_nonneg hG (S.vartheta φ z)
    change 0 ≤ S.fiberNormSq z (φ z) at hφn
    change 0 ≤ S.fiberNormSq z (S.dbar φ z) at hdn
    change 0 ≤ S.fiberNormSq z (S.vartheta φ z) at hvn
    by_cases hzK : z ∈ tsupport χ
    · have hzUc := hU_sub (hχ_sub hzK)
      obtain ⟨φ', hφ'_cd, hev⟩ := exists_smooth_local_extension S hφ.1 hz
      have hev' : (fun w => (χ w : ℂ) • φ' w) =ᶠ[nhds z] fun w => (χ w : ℂ) • φ w :=
        hev.mono fun w hw => by simp only [hw]
      have hφz : φ' z = φ z := hev.self_of_nhds
      have hL := hleib φ' hφ'_cd.contDiffOn
      simp only at hL
      obtain ⟨hd, hv, -, hbdD, hbdV, -⟩ := hL z hzUc
      rw [hφz] at hd hbdD hbdV
      have hX0 : 0 ≤ Real.sqrt (∑ j : Fin n, ‖(sys.L j).apply (cplx χ) z‖ ^ 2) :=
        Real.sqrt_nonneg _
      have hXB := hNL z hzK
      constructor
      · rw [← dbar_congr_of_eventuallyEq' S hz hev', hd, dbar_congr_of_eventuallyEq' S hz hev]
        have h := fiberNormSq_leibniz_bound S hz (χ z) (S.dbar φ z) _ (φ z)
          (Nat.cast_nonneg n) hX0 hbdD
        have e1 := mul_le_mul_of_nonneg_right (hχsq z) hdn
        have e2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hXB (Nat.cast_nonneg n)) hφn
        linarith
      · rw [← vartheta_congr_of_eventuallyEq' S hz hev', hv,
          vartheta_congr_of_eventuallyEq' S hz hev]
        have h := fiberNormSq_leibniz_bound S hz (χ z) (S.vartheta φ z) _ (φ z)
          (Nat.cast_nonneg q) hX0 hbdV
        have e1 := mul_le_mul_of_nonneg_right (hχsq z) hvn
        have e2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hXB (Nat.cast_nonneg q)) hφn
        linarith
    · have hev0 : (fun w => (χ w : ℂ) • φ w) =ᶠ[nhds z] (0 : PQForm n p q) := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hzK] with x hx
        simp [image_eq_zero_of_notMem_tsupport hx]
      rw [dbar_congr_of_eventuallyEq' S hz hev0, vartheta_congr_of_eventuallyEq' S hz hev0,
        S.dbar_zero, S.vartheta_zero]
      have h0 : ∀ {q' : ℕ}, S.fiberNormSq z ((0 : PQForm n p q') z) = 0 := fun {q'} => by
        change C87.fiberMetricNormSq (S.G z) (0 : FormFiber n p q') = 0
        simp
      rw [h0, h0]
      have hM0 : 0 ≤ 2 * Mχ ^ 2 := by positivity
      have hn0 : 0 ≤ 2 * ((n : ℝ) * B') := by positivity
      have hq0 : 0 ≤ 2 * ((q : ℝ) * B') := by positivity
      exact ⟨add_nonneg (mul_nonneg hM0 hdn) (mul_nonneg hn0 hφn),
        add_nonneg (mul_nonneg hM0 hvn) (mul_nonneg hq0 hφn)⟩
  have h1 := l2NormSq_le_of_pointwise hdL2 hφL2 fun z hz => (hpt z hz).1
  have h2 := l2NormSq_le_of_pointwise hvL2 hφL2 fun z hz => (hpt z hz).2
  have h3 := l2NormSq_real_smul_le' hχ_cd.continuous hbd hφL2
  have n1 := S.l2NormSq_nonneg (S.dbar φ)
  have n2 := S.l2NormSq_nonneg (S.vartheta φ)
  have n3 := S.l2NormSq_nonneg φ
  simp only [C83.W9.Setting.classicalEnergy]
  have hM0 : 0 ≤ Mχ ^ 2 := sq_nonneg _
  have hnB : 0 ≤ (n : ℝ) * B' := mul_nonneg (Nat.cast_nonneg n) hB'0
  have hqB : 0 ≤ (q : ℝ) * B' := mul_nonneg (Nat.cast_nonneg q) hB'0
  linarith [mul_nonneg hM0 n1, mul_nonneg hM0 n2, mul_nonneg hM0 n3, mul_nonneg hnB n1,
    mul_nonneg hnB n2, mul_nonneg hnB n3, mul_nonneg hqB n1, mul_nonneg hqB n2,
    mul_nonneg hqB n3]

/-- Fixed-`δ` regularized energy is bounded by the tangential norm (supremum formula,
`TangentialBesselOp.tanBesselReg_bounds` part 2). -/
private lemma tanRegEnergy_le_tangentialNormSq {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) {τ : ℝ} (m : ℕ) (hτm : τ + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u)
    (htop : C83.W9.tangentialNormSq sys τ (fun z => (χ z : ℂ) • u z) < ⊤)
    {δ : ℝ} (hδ : 0 < δ) :
    tanRegEnergy S sys τ δ m χ u ≤
      (C83.W9.tangentialNormSq sys τ (fun z => (χ z : ℂ) • u z)).toReal := by
  obtain ⟨K, -, hK⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχ_cd hχ_cs
    (hχ_sub.trans hU_sub)
  obtain ⟨hmem, -⟩ := hK u hu
  have hbds := TangentialBesselOp.tanBesselReg_bounds (p := p) (q := q) S sys hU hU_sub
    hχ_cd hχ_cs hχ_sub τ m hτm
  have hτm' : τ ≤ (2 * m : ℝ) := by linarith
  have hfac := fun a : FormIdx n p q => tanBesselL2_halfSpace_facts hτm' hδ (hmem a.1 a.2).1
  have hle : ∀ a : FormIdx n p q,
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 τ δ m
        (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 ≤
      C83.W9.scalarTangentialNormSq τ
        (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) := by
    intro a
    rw [hbds.2.1 _ (hmem a.1 a.2).2]
    exact le_iSup₂ (f := fun δ' (_ : 0 < δ') => ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖TangentialBesselOp.tanBesselL2 τ δ' m
        (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2) δ hδ
  unfold tanRegEnergy
  rw [MeasureTheory.lintegral_finset_sum' _ fun a _ => (hfac a).1]
  refine ENNReal.toReal_mono htop.ne ?_
  refine (Finset.sum_le_sum fun a _ => hle a).trans ?_
  unfold C83.W9.tangentialNormSq
  rw [Fintype.sum_prod_type]

/-- Base stage `r = 0`: uniform tangential `ε`-regularity of the regularized solutions on a
cutoff. -/
private lemma stage_base {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε Csub : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε Csub) (hε1 : ε ≤ 1)
    {α : PQForm n p q} (hα : C83.W9.MemL2Form S α) {W_reg : ℝ → PQForm n p q}
    (hreg : RegProps S α W_reg) (hcomm : CommProps S sys U ε Csub α W_reg)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (m : ℕ) (hm : ε + 2 ≤ (2 * m : ℝ)) :
    StageBound S sys W_reg ε 0 m χ := by
  classical
  have hq1 : 1 ≤ q := hsub.2.1
  -- (b1) the order-`0` regularized tangential Bessel energy is `L²`-bounded uniformly in `δ`
  -- (symbol `(1 + δ ⟨ξ⟩²)^{-m} ≤ 1`, plus the compact-cutoff chart `L²` bound).
  have hL2 : ∃ K : ℝ, 0 ≤ K ∧ ∀ {δ : ℝ}, 0 < δ → ∀ {q' : ℕ} (u : PQForm n p q'),
      C83.W9.MemL2Form S u → tanRegEnergy S sys 0 δ m χ u ≤ K * S.l2NormSq u := by
    obtain ⟨-, -, -, -, -, -, hU_sub, -⟩ := id hsub
    obtain ⟨K, hK0, hK⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχ_cd hχ_cs
      (hχ_sub.trans hU_sub)
    refine ⟨K, hK0, fun {δ} hδ {q'} u hu => ?_⟩
    obtain ⟨hmem, hsum⟩ := hK u hu
    have hm0 : (0 : ℝ) ≤ (2 * m : ℝ) := by positivity
    have hfac := fun a : FormIdx n p q' =>
      tanBesselL2_halfSpace_facts hm0 hδ (hmem a.1 a.2).1
    have hT : ∀ a : FormIdx n p q',
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 0 δ m
            (C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2) y‖ₑ ^ 2 ≤
          ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys (fun z => (χ z : ℂ) • u z) a.1 a.2 y‖ₑ ^ 2 := by
      intro a
      have := (memLp_tanBesselL2_halfSpace 0 m hm0 hδ (hmem a.1 a.2).1).2
      simpa using this
    unfold tanRegEnergy
    rw [MeasureTheory.lintegral_finset_sum' _ fun a _ => (hfac a).1]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hK0 (S.l2NormSq_nonneg u))
      ((Finset.sum_le_sum fun a _ => hT a).trans hsum)
  -- (b2) uniform tangential `ε`-regularity of `χ W_η`: the subelliptic estimate extended (by
  -- Friedrichs density) to `H¹ ∩ DomQ` forms supported in `U`, together with
  -- `Q₁(χ u) ≤ C Q₁(u)`, and `tanRegEnergy ε δ ≤ |||χ W_η|||_ε²` (supremum formula of
  -- `TangentialBesselOp.tanBesselReg_bounds`).
  have hEps : ∃ K' : ℝ, ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
      tanRegEnergy S sys (0 + ε) δ m χ (W_reg η) ≤ K' := by
    obtain ⟨hp, -, hqn, -, hCsub, hU, hU_sub, hest⟩ := id hsub
    obtain ⟨Cχ, hCχ0, hCχ⟩ := classicalEnergy_cutoff_le S sys hU_sub hp hq1 hqn hχ_cd hχ_cs hχ_sub
    obtain ⟨K, hK0, hK⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχ_cd hχ_cs
      (hχ_sub.trans hU_sub)
    have hεm : ε ≤ (2 * m : ℝ) := by linarith
    have hα0 := S.l2NormSq_nonneg α
    refine ⟨Csub * (Cχ * (2 + 2 * S.l2NormSq α)), fun {η δ} hη hη1 hδ => ?_⟩
    rw [zero_add]
    obtain ⟨hW, -, hEW⟩ := hreg hη hη1
    have hgrad0 : 0 ≤ gradL2NormSq S (W_reg η) :=
      Finset.sum_nonneg fun k _ => S.l2NormSq_nonneg _
    have hQW : S.Q1Diag (W_reg η) ≤ S.l2NormSq α := by nlinarith [mul_nonneg hη.le hgrad0]
    have hWL2 : C83.W9.MemL2Form S (W_reg η) := (C83.W9.Setting.weakDbar_spec hW.1).1
    obtain ⟨Cu, hCu⟩ := tanRegEnergy_le_of_near S sys hK0 (fun w hw => hK w hw) hεm hδ hWL2
    have happrox : ∀ {ε0 : ℝ}, 0 < ε0 → ε0 ≤ 1 → ∃ φ : PQForm n p q,
        C83.W9.MemL2Form S φ ∧
        tanRegEnergy S sys ε δ m χ φ ≤ Csub * (Cχ * (2 + 2 * S.l2NormSq α)) ∧
        S.l2NormSq (φ - W_reg η) ≤ ε0 := by
      intro ε0 hε0 hε01
      obtain ⟨φ, hφ, hφW⟩ := smoothDomQ_dense_in_domQ S hp hq1 hqn hW hε0
      obtain ⟨hφdom, -, -⟩ :=
        BoundaryCoords.smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hqn hφ.1 hφ.2
      have hφL2 : C83.W9.MemL2Form S φ := (C83.W9.Setting.weakDbar_spec hφdom.1).1
      have hdpq := cutoff_smul_mem_dpq S sys hU_sub hq1 hqn hχ_cd hχ_cs hχ_sub hφ
      have htan := hest _ hdpq
      have hCE := hCχ φ hφ
      have hEq := classicalEnergy_eq_Q1Diag_of_smooth S hp hqn hφ
      have h2 := Q1Diag_le_two_mul hq1 hφdom hW
      have hl2 : S.l2NormSq (φ - W_reg η) ≤ S.Q1Diag (φ - W_reg η) := by
        have := S.l2NormSq_nonneg (S.weakDbar (φ - W_reg η))
        have := S.l2NormSq_nonneg (S.dbarStar (φ - W_reg η))
        simp only [C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag]
        linarith
      have hCE0 := S.classicalEnergy_nonneg (fun z => (χ z : ℂ) • φ z)
      have htop : C83.W9.tangentialNormSq sys ε (fun z => (χ z : ℂ) • φ z) < ⊤ :=
        lt_of_le_of_lt htan ENNReal.ofReal_lt_top
      have hE := tanRegEnergy_le_tangentialNormSq S sys hU hU_sub hχ_cd hχ_cs hχ_sub m hm
        hφL2 htop hδ
      have hT : (C83.W9.tangentialNormSq sys ε (fun z => (χ z : ℂ) • φ z)).toReal ≤
          Csub * S.classicalEnergy (fun z => (χ z : ℂ) • φ z) :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCsub.le hCE0) htan
      have hQφ : S.classicalEnergy φ ≤ 2 + 2 * S.l2NormSq α := by
        rw [hEq]
        linarith
      refine ⟨φ, hφL2, ?_, by linarith⟩
      calc tanRegEnergy S sys ε δ m χ φ
          ≤ Csub * S.classicalEnergy (fun z => (χ z : ℂ) • φ z) := hE.trans hT
        _ ≤ Csub * (Cχ * S.classicalEnergy φ) := mul_le_mul_of_nonneg_left hCE hCsub.le
        _ ≤ Csub * (Cχ * (2 + 2 * S.l2NormSq α)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQφ hCχ0) hCsub.le
    refine le_of_forall_pos_le_add fun t ht => ?_
    set Cu' : ℝ := max Cu 0 with hCu'
    have hCu'0 : 0 ≤ Cu' := le_max_right _ _
    set κ : ℝ := (Cu' + 1) / t with hκ_def
    have hκ : 0 < κ := by positivity
    set ε0 : ℝ := min 1 (t / (4 * κ * (K + 1))) with hε0_def
    have hε0 : 0 < ε0 := lt_min one_pos (by positivity)
    obtain ⟨φ, hφL2, hφE, hφd⟩ := happrox hε0 (min_le_left _ _)
    have h := hCu hφL2 hκ
    have hd0 := S.l2NormSq_nonneg (φ - W_reg η)
    have hε0le : ε0 ≤ t / (4 * κ * (K + 1)) := min_le_right _ _
    have e1 : (K + 1) * (t / (4 * κ * (K + 1))) = t / (4 * κ) := by
      field_simp
    have e2 : 2 * κ * (t / (4 * κ)) = t / 2 := by
      field_simp
      ring
    have h1 : 2 * κ * (K * S.l2NormSq (φ - W_reg η)) ≤ t / 2 := by
      have hA : K * S.l2NormSq (φ - W_reg η) ≤ (K + 1) * ε0 := by
        have := mul_le_mul_of_nonneg_left hφd hK0
        nlinarith
      have hB : (K + 1) * ε0 ≤ t / (4 * κ) := by
        rw [← e1]
        exact mul_le_mul_of_nonneg_left hε0le (by linarith)
      rw [← e2]
      exact mul_le_mul_of_nonneg_left (hA.trans hB) (by positivity)
    have e3 : (2 * κ)⁻¹ * (Cu' + 1) = t / 2 := by
      rw [hκ_def]
      field_simp
    have h2 : (2 * κ)⁻¹ * Cu ≤ t / 2 := by
      rw [← e3]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [le_max_left Cu 0]
    linarith
  -- (b3) `L²` memberships of `∂̄ W_η`, `∂̄* W_η`, `∂_k W_η`
  have hmem : ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      C83.W9.MemL2Form S (S.weakDbar (W_reg η)) ∧ C83.W9.MemL2Form S (S.dbarStar (W_reg η)) ∧
        ∀ k, C83.W9.MemL2Form S (partialDirWeak S (W_reg η) k) := by
    intro η hη hη1
    have hdom := (hreg hη hη1).1
    refine ⟨(C83.W9.Setting.weakDbar_spec hdom.1).2.1, ?_, fun k => ?_⟩
    · have hs := (C83.W9.Setting.dbarStar_spec hdom.2).2.2
      rw [if_pos hq1] at hs
      exact hs.1
    · unfold partialDirWeak
      split_ifs with h
      · exact h.choose_spec.2.1
      · exact C83.W9.MemL2Form.zero S
  obtain ⟨K, hK0, hK⟩ := hL2
  obtain ⟨K', hK'⟩ := hEps
  refine ⟨K' + K * S.l2NormSq α + K * S.l2NormSq α + K * S.l2NormSq α,
    fun {η δ} hη hη1 hδ => ?_⟩
  obtain ⟨hdb, hds, hdk⟩ := hmem hη hη1
  have hE := (hreg hη hη1).2.2
  have hgrad0 : 0 ≤ gradL2NormSq S (W_reg η) :=
    Finset.sum_nonneg fun k _ => S.l2NormSq_nonneg _
  have h1 := S.l2NormSq_nonneg (S.weakDbar (W_reg η))
  have h2 := S.l2NormSq_nonneg (S.dbarStar (W_reg η))
  have h3 := S.l2NormSq_nonneg (W_reg η)
  have hQ : S.Q1Diag (W_reg η) = S.l2NormSq (S.weakDbar (W_reg η)) +
      S.l2NormSq (S.dbarStar (W_reg η)) + S.l2NormSq (W_reg η) := rfl
  have hηg : η * gradL2NormSq S (W_reg η) ≤ S.l2NormSq α := by
    nlinarith [mul_nonneg hη.le hgrad0]
  have hb1 : tanRegDbarEnergy S sys 0 δ m χ (W_reg η) ≤ K * S.l2NormSq α := by
    refine (hK hδ _ hdb).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    nlinarith [mul_nonneg hη.le hgrad0]
  have hb2 : tanRegDbarStarEnergy S sys 0 δ m χ (W_reg η) ≤ K * S.l2NormSq α := by
    refine (hK hδ _ hds).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    nlinarith [mul_nonneg hη.le hgrad0]
  have hb3 : η * tanRegGradEnergy S sys 0 δ m χ (W_reg η) ≤ K * S.l2NormSq α := by
    have hsum : tanRegGradEnergy S sys 0 δ m χ (W_reg η) ≤ K * gradL2NormSq S (W_reg η) := by
      unfold tanRegGradEnergy gradL2NormSq
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hK hδ _ (hdk k)
    calc η * tanRegGradEnergy S sys 0 δ m χ (W_reg η)
        ≤ η * (K * gradL2NormSq S (W_reg η)) := mul_le_mul_of_nonneg_left hsum hη.le
      _ = K * (η * gradL2NormSq S (W_reg η)) := by ring
      _ ≤ K * S.l2NormSq α := mul_le_mul_of_nonneg_left hηg hK0
  have hb0 := hK' hη hη1 hδ
  linarith

/-- Common right-hand side of the conversion sub-steps of `stage_step` (Step 3): `Q₁` and the
`η`-gradient of `T W_η` (`T = locFormTanBessel r δ m χm`), its tangential `ε`-norm, the
stage-`r_prev` energies on the outer cutoff `χo`, and the global energy of `W_η`. -/
private noncomputable def convRHS {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (W : PQForm n p q) (ε r_prev r δ η : ℝ) (m : ℕ)
    (χm χo : Cn n → ℝ) : ℝ :=
  S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χm W) +
    η * gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χm W) +
    (C83.W9.tangentialNormSq sys ε (TangentialBesselOp.locFormTanBessel S sys r δ m χm W)).toReal +
    tanRegEnergy S sys (r_prev + ε) δ m χo W + tanRegDbarEnergy S sys r_prev δ m χo W +
    tanRegDbarStarEnergy S sys r_prev δ m χo W + η * tanRegGradEnergy S sys r_prev δ m χo W +
    S.Q1Diag W + η * gradL2NormSq S W

/-- Triangle bound `‖u‖² ≤ 2 ‖v‖² + 2 ‖v - u‖²` for `L²` forms. -/
private lemma l2NormSq_le_two_sub {n p q' : ℕ} {S : C83.W9.Setting n} {u v : PQForm n p q'}
    (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    S.l2NormSq u ≤ 2 * S.l2NormSq v + 2 * S.l2NormSq (v - u) := by
  have hneg : S.l2NormSq (u - v) = S.l2NormSq (v - u) := by
    unfold C83.W9.Setting.l2NormSq C83.W9.Setting.fiberNormSq
    refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
    simp only [Pi.sub_apply]
    refine congrArg Complex.re ?_
    rw [C87.fiberMetricInner_sub_left, C87.fiberMetricInner_sub_right,
      C87.fiberMetricInner_sub_right, C87.fiberMetricInner_sub_left,
      C87.fiberMetricInner_sub_right, C87.fiberMetricInner_sub_right]
    ring
  have heq : u = v + (u - v) := by funext z; simp
  have h1 := l2NormSq_add_le_two hv (W9KohnNirenberg.memL2Form_sub hu hv)
  rw [← heq, hneg] at h1
  exact h1

open MeasureTheory in
open scoped ENNReal in
/-- Universal inner-cutoff conversion at order `r` for any `L²` `(p, q')`-form `v`:
`tanRegEnergy r χi v ≤ C · (‖T_m v‖² + tanRegEnergy r_prev χo v + ‖v‖²)`, uniformly in `δ > 0`,
where `T_m = locFormTanBessel S sys r δ m χm`. Uses `χi χm = χi`, `χm χo = χm`, the `L²`
cutoff commutator `CommutatorSymbol.tanBessel_global_commutator_bound`, and `r - 1 ≤ r_prev`. -/
private lemma tanRegEnergy_le_l2NormSq_locFormTanBessel {n p q' : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {χi χm χo : Cn n → ℝ}
    (hχi_cd : ContDiff ℝ ∞ χi) (hχi_cs : HasCompactSupport χi) (hχi_sub : tsupport χi ⊆ U)
    (hχm_cd : ContDiff ℝ ∞ χm) (hχm_cs : HasCompactSupport χm) (hχm_sub : tsupport χm ⊆ U)
    (hχo_cd : ContDiff ℝ ∞ χo) (hχo_cs : HasCompactSupport χo) (hχo_sub : tsupport χo ⊆ U)
    (hmi : ∃ O : Set (Cn n), IsOpen O ∧ tsupport χi ⊆ O ∧ ∀ z ∈ O, χm z = 1)
    (hom : ∀ z ∈ tsupport χm, χo z = 1)
    {r_prev r : ℝ} (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + ε + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ v : PQForm n p q', C83.W9.MemL2Form S v →
      tanRegEnergy S sys r δ m χi v ≤
        C * (S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χm v) +
          tanRegEnergy S sys r_prev δ m χo v + S.l2NormSq v) := by
  classical
  let _ := hrp0
  let _ := hr_lo
  obtain ⟨Oi, -, hiOi, hOi1⟩ := hmi
  have hχi_U : tsupport χi ⊆ sys.Uc := hχi_sub.trans hU_sub
  have hχm_U : tsupport χm ⊆ sys.Uc := hχm_sub.trans hU_sub
  have hχo_U : tsupport χo ⊆ sys.Uc := hχo_sub.trans hU_sub
  have hrm : r ≤ (2 * m : ℝ) := by linarith
  have hpm : r_prev ≤ (2 * m : ℝ) := by linarith
  have hr1m : r - 1 ≤ (2 * m : ℝ) := by linarith
  have hr1p : r - 1 ≤ r_prev := by linarith
  have hr2p : r - 1 - 1 ≤ r_prev := by linarith
  have him : ∀ z, χi z * χm z = χi z := fun z => by
    by_cases hz : χi z = 0
    · rw [hz, zero_mul]
    · rw [hOi1 z (hiOi (subset_tsupport _ hz)), mul_one]
  have hmo : ∀ z, χm z * χo z = χm z := fun z => by
    by_cases hz : χm z = 0
    · rw [hz, zero_mul]
    · rw [hom z (subset_tsupport _ hz), mul_one]
  obtain ⟨hi_cd, hi_cs⟩ :=
    chartLift_props sys (k := fun _ => (1 : ℝ)) contDiffOn_const hχi_cd hχi_cs hχi_U
  obtain ⟨hm_cd, hm_cs⟩ :=
    chartLift_props sys (k := fun _ => (1 : ℝ)) contDiffOn_const hχm_cd hχm_cs hχm_U
  obtain ⟨Mi, hMi⟩ := hi_cs.exists_bound_of_continuous hi_cd.continuous
  have hMi0 : 0 ≤ Mi := (norm_nonneg _).trans (hMi 0)
  obtain ⟨CK, hCK0, hCK⟩ := CommutatorSymbol.tanBessel_global_commutator_bound r m hrm hi_cd hi_cs
  obtain ⟨CL, hCL0, hCL⟩ := lintegral_tanBesselL2_mul_le (r - 1) m hr1m hm_cd hm_cs
  obtain ⟨Km, hKm0, hKm⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχm_cd hχm_cs hχm_U
  obtain ⟨Ko, hKo0, hKo⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχo_cd hχo_cs hχo_U
  obtain ⟨Ki, -, hKi⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχi_cd hχi_cs hχi_U
  refine ⟨2 * Mi ^ 2 * Ko + 2 * CK * (2 * CL) + 2 * CK * (CL * Ko + Km), by positivity,
    fun {δ} hδ v hv => ?_⟩
  set Tv : PQForm n p q' := TangentialBesselOp.locFormTanBessel S sys r δ m χm v with hTv_def
  obtain ⟨_, _, hTpkg, _⟩ := TanBesselFixedDelta.locFormTanBessel_l2_package (p := p) (q := q')
    S sys hU hU_sub hχm_cd hχm_cs hχm_sub r m (by linarith) hδ
  have hTvL2 : C83.W9.MemL2Form S Tv := (hTpkg v hv).1
  have hχo_Tv : (fun z => (χo z : ℂ) • Tv z) = Tv := by
    funext z
    by_cases hz : z ∈ tsupport χm
    · rw [hom z hz]; simp
    · have hχm0 : χm z = 0 := image_eq_zero_of_notMem_tsupport hz
      have hTv0 : Tv z = 0 := by
        rw [hTv_def]
        unfold TangentialBesselOp.locFormTanBessel
        refine ofCoeff_pqForm_eq_zero_at' sys _ fun I J => ?_
        split_ifs
        · rw [hχm0]; simp
        · rfl
      rw [hTv0, smul_zero]
  obtain ⟨hmemTv_o, hLTv⟩ := hKo Tv hTvL2
  rw [hχo_Tv] at hmemTv_o hLTv
  obtain ⟨hmemi, -⟩ := hKi v hv
  obtain ⟨hmemm, hLm⟩ := hKm v hv
  obtain ⟨hmemo, hLo⟩ := hKo v hv
  have hcomp : ∀ a : FormIdx n p q',
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χi z : ℂ) • v z) a.1 a.2) y‖ₑ ^ 2 ≤
        2 * ENNReal.ofReal (Mi ^ 2) * (∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys Tv a.1 a.2 y‖ₑ ^ 2) +
        2 * ENNReal.ofReal CK * (ENNReal.ofReal CL *
          (2 * (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 r_prev δ m
              (C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • v z) a.1 a.2) y‖ₑ ^ 2) +
            (∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • v z) a.1 a.2 y‖ₑ ^ 2)) +
          (∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • v z) a.1 a.2 y‖ₑ ^ 2)) := by
    intro a
    obtain ⟨um, hum⟩ : ∃ f, f = C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • v z) a.1 a.2 :=
      ⟨_, rfl⟩
    obtain ⟨uo, huo⟩ : ∃ f, f = C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • v z) a.1 a.2 :=
      ⟨_, rfl⟩
    obtain ⟨ci, hci⟩ : ∃ f, f = chartLift sys (fun _ => (1 : ℝ)) χi := ⟨_, rfl⟩
    obtain ⟨cm, hcm⟩ : ∃ f, f = chartLift sys (fun _ => (1 : ℝ)) χm := ⟨_, rfl⟩
    obtain ⟨Tva, hTva⟩ : ∃ f, f = C83.W9.tildeCoeff sys Tv a.1 a.2 := ⟨_, rfl⟩
    rw [← hum, ← huo, ← hTva]
    have hum_mem : MemLp um 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
      rw [hum]; exact (hmemm a.1 a.2).1
    have huo_mem : MemLp uo 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
      rw [huo]; exact (hmemo a.1 a.2).1
    have hTva_mem : MemLp Tva 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
      rw [hTva]; exact (hmemTv_o a.1 a.2).1
    have hui : C83.W9.tildeCoeff sys (fun z => (χi z : ℂ) • v z) a.1 a.2 =
        fun y => ci y * um y := by
      rw [hum, hci]; exact tildeCoeff_cutoff_mul sys him v a.1 a.2
    have hum_eq : um = fun y => cm y * uo y := by
      rw [hum, huo, hcm]; exact tildeCoeff_cutoff_mul sys hmo v a.1 a.2
    have hcicm : ∀ y, ci y * cm y = ci y := fun y => by
      rw [hci, hcm]; exact chartLift_one_mul sys him y
    have hTv_tc : ∀ y : C87.ChartSpace n, y.2 ≤ 0 →
        Tva y = cm y * TangentialBesselOp.tanBesselL2 r δ m um y := by
      intro y hy
      rw [hTva, hTv_def, TanBesselSlice.tildeCoeff_locFormTanBessel, hcm, hum]
      by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · rw [if_pos ⟨hyU, hy⟩]
        unfold chartLift
        rw [if_pos hyU, one_mul]
      · rw [if_neg fun h => hyU h.1]
        unfold chartLift
        rw [if_neg hyU, zero_mul]
    have hpt : ∀ y ∈ C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y‖ₑ ^ 2 ≤
          2 * (ENNReal.ofReal (Mi ^ 2) * ‖Tva y‖ₑ ^ 2) +
          2 * ‖ci y * TangentialBesselOp.tanBesselL2 r δ m um y -
              TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y‖ₑ ^ 2 := by
      intro y hy
      have hciTv : ci y * TangentialBesselOp.tanBesselL2 r δ m um y = ci y * Tva y := by
        rw [hTv_tc y (le_of_lt hy), ← mul_assoc, hcicm]
      have e : TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y =
          ci y * Tva y +
            -(ci y * TangentialBesselOp.tanBesselL2 r δ m um y -
              TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y) := by
        rw [hciTv]; ring
      have h2 : ‖ci y * Tva y‖ₑ ^ 2 ≤ ENNReal.ofReal (Mi ^ 2) * ‖Tva y‖ₑ ^ 2 := by
        rw [enorm_mul, mul_pow]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hci]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hMi y) 2)
      calc ‖TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y‖ₑ ^ 2
          ≤ 2 * (‖ci y * Tva y‖ₑ ^ 2 +
              ‖-(ci y * TangentialBesselOp.tanBesselL2 r δ m um y -
                TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y)‖ₑ ^ 2) := by
            have h := enorm_add_sq_le_cp (ci y * Tva y)
              (-(ci y * TangentialBesselOp.tanBesselL2 r δ m um y -
                TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y))
            rwa [← e] at h
        _ ≤ _ := by rw [enorm_neg, mul_add]; gcongr
    have hmeas : AEMeasurable (fun y => 2 * (ENNReal.ofReal (Mi ^ 2) * ‖Tva y‖ₑ ^ 2))
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      ((hTva_mem.aestronglyMeasurable.enorm.pow_const 2).const_mul _).const_mul _
    have hcomm := hCK hδ um hum_mem
    rw [← hci] at hcomm
    have hL := hCL hδ uo huo_mem
    rw [← hcm, ← hum_eq] at hL
    have hS4 : ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 (r - 1) δ m um y‖ₑ ^ 2 ≤
        ENNReal.ofReal CL *
          (2 * (∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖TangentialBesselOp.tanBesselL2 r_prev δ m uo y‖ₑ ^ 2) +
            (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖uo y‖ₑ ^ 2)) := by
      refine hL.trans ?_
      gcongr
      exact (add_le_add (lintegral_tanBesselL2_mono m hr1p hpm hδ huo_mem)
        (lintegral_tanBesselL2_mono m hr2p hpm hδ huo_mem)).trans_eq (two_mul _).symm
    rw [hui]
    calc ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y‖ₑ ^ 2
        ≤ ∫⁻ y in C83.W9.HalfSpaceOpen n,
            (2 * (ENNReal.ofReal (Mi ^ 2) * ‖Tva y‖ₑ ^ 2) +
              2 * ‖ci y * TangentialBesselOp.tanBesselL2 r δ m um y -
                TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y‖ₑ ^ 2) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n) hpt)
      _ = 2 * (ENNReal.ofReal (Mi ^ 2) *
              ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖Tva y‖ₑ ^ 2) +
            2 * ∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖ci y * TangentialBesselOp.tanBesselL2 r δ m um y -
                TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y‖ₑ ^ 2 := by
          rw [lintegral_add_left' hmeas, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (by norm_num)]
      _ ≤ 2 * (ENNReal.ofReal (Mi ^ 2) * ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖Tva y‖ₑ ^ 2) +
            2 * (ENNReal.ofReal CK * (ENNReal.ofReal CL *
              (2 * (∫⁻ y in C83.W9.HalfSpaceOpen n,
                ‖TangentialBesselOp.tanBesselL2 r_prev δ m uo y‖ₑ ^ 2) +
                (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖uo y‖ₑ ^ 2)) +
              (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖um y‖ₑ ^ 2))) := by
          gcongr
          refine hcomm.trans ?_
          gcongr
      _ = _ := by ring
  -- assemble over `FormIdx n p q'`
  have hfac_i := fun a : FormIdx n p q' => tanBesselL2_halfSpace_facts hrm hδ (hmemi a.1 a.2).1
  have hfac_o := fun a : FormIdx n p q' => tanBesselL2_halfSpace_facts hpm hδ (hmemo a.1 a.2).1
  have hEi : tanRegEnergy S sys r δ m χi v =
      (∑ a : FormIdx n p q', ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χi z : ℂ) • v z) a.1 a.2) y‖ₑ ^ 2).toReal := by
    unfold tanRegEnergy
    rw [MeasureTheory.lintegral_finset_sum' _ fun a _ => (hfac_i a).1]
  have hEo : tanRegEnergy S sys r_prev δ m χo v =
      (∑ a : FormIdx n p q', ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 r_prev δ m
          (C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • v z) a.1 a.2) y‖ₑ ^ 2).toReal := by
    unfold tanRegEnergy
    rw [MeasureTheory.lintegral_finset_sum' _ fun a _ => (hfac_o a).1]
  set LTvn := ∑ a : FormIdx n p q', ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖C83.W9.tildeCoeff sys Tv a.1 a.2 y‖ₑ ^ 2 with hLTvn
  set Pn := ∑ a : FormIdx n p q', ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖TangentialBesselOp.tanBesselL2 r_prev δ m
        (C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • v z) a.1 a.2) y‖ₑ ^ 2 with hPn
  set Lon := ∑ a : FormIdx n p q', ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • v z) a.1 a.2 y‖ₑ ^ 2 with hLon
  set Lmn := ∑ a : FormIdx n p q', ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • v z) a.1 a.2 y‖ₑ ^ 2 with hLmn
  have hLTvfin : LTvn ≠ ⊤ := (lt_of_le_of_lt hLTv ENNReal.ofReal_lt_top).ne
  have hPfin : Pn ≠ ⊤ := ENNReal.sum_ne_top.mpr fun a _ => (hfac_o a).2.ne
  have hLofin : Lon ≠ ⊤ := (lt_of_le_of_lt hLo ENNReal.ofReal_lt_top).ne
  have hLmfin : Lmn ≠ ⊤ := (lt_of_le_of_lt hLm ENNReal.ofReal_lt_top).ne
  have hX : ∑ a : FormIdx n p q', ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χi z : ℂ) • v z) a.1 a.2) y‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal (Mi ^ 2) * LTvn +
        2 * ENNReal.ofReal CK * (ENNReal.ofReal CL * (2 * Pn + Lon) + Lmn) := by
    refine (Finset.sum_le_sum fun a _ => hcomp a).trans_eq ?_
    rw [hLTvn, hPn, hLon, hLmn]
    simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
  have h2 : (2 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hPL : 2 * Pn + Lon ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h2 hPfin, hLofin⟩
  have hPLm : ENNReal.ofReal CL * (2 * Pn + Lon) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPL
  have hK1 : 2 * ENNReal.ofReal (Mi ^ 2) * LTvn ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 ENNReal.ofReal_ne_top) hLTvfin
  have hK2 : 2 * ENNReal.ofReal CK * (ENNReal.ofReal CL * (2 * Pn + Lon) + Lmn) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 ENNReal.ofReal_ne_top)
      (ENNReal.add_ne_top.mpr ⟨hPLm, hLmfin⟩)
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK1, hK2⟩) hX
  rw [← hEi, ENNReal.toReal_add hK1 hK2] at hreal
  simp only [ENNReal.toReal_mul] at hreal
  rw [ENNReal.toReal_add hPLm hLmfin] at hreal
  simp only [ENNReal.toReal_mul] at hreal
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top h2 hPfin) hLofin] at hreal
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg Mi),
    ENNReal.toReal_ofReal hCK0, ENNReal.toReal_ofReal hCL0, ← hEo] at hreal
  norm_num at hreal
  have hLTv' : LTvn.toReal ≤ Ko * S.l2NormSq Tv :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKo0 (S.l2NormSq_nonneg _)) hLTv
  have hLo' : Lon.toReal ≤ Ko * S.l2NormSq v :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKo0 (S.l2NormSq_nonneg _)) hLo
  have hLm' : Lmn.toReal ≤ Km * S.l2NormSq v :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKm0 (S.l2NormSq_nonneg _)) hLm
  have hTv0 : 0 ≤ S.l2NormSq Tv := S.l2NormSq_nonneg _
  have hv0 : 0 ≤ S.l2NormSq v := S.l2NormSq_nonneg _
  have hEo0 : 0 ≤ tanRegEnergy S sys r_prev δ m χo v := ENNReal.toReal_nonneg
  have g0 := mul_le_mul_of_nonneg_left hLTv' (by positivity : (0 : ℝ) ≤ 2 * Mi ^ 2)
  have g1 := mul_le_mul_of_nonneg_left hLo' (by positivity : (0 : ℝ) ≤ 2 * CK * CL)
  have g2 := mul_le_mul_of_nonneg_left hLm' (by positivity : (0 : ℝ) ≤ 2 * CK)
  set R : ℝ := S.l2NormSq Tv + tanRegEnergy S sys r_prev δ m χo v + S.l2NormSq v
  have f0 := mul_le_mul_of_nonneg_left (show S.l2NormSq Tv ≤ R by linarith)
    (by positivity : (0 : ℝ) ≤ 2 * Mi ^ 2 * Ko)
  have f1 := mul_le_mul_of_nonneg_left (show tanRegEnergy S sys r_prev δ m χo v ≤ R by linarith)
    (by positivity : (0 : ℝ) ≤ 2 * CK * (2 * CL))
  have f2 := mul_le_mul_of_nonneg_left (show S.l2NormSq v ≤ R by linarith)
    (by positivity : (0 : ℝ) ≤ 2 * CK * (CL * Ko + Km))
  linarith

/-- **(C2) reduced to (K1) + (K2)**: `∂̄` at tangential level `r` on `χi`, uniformly in
`δ > 0`, `η ∈ (0,1]` and `W ∈ InSmoothH1Closure S p q`. -/
private lemma tanRegDbarEnergy_le_conv {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {χi χm χo : Cn n → ℝ}
    (hχi_cd : ContDiff ℝ ∞ χi) (hχi_cs : HasCompactSupport χi) (hχi_sub : tsupport χi ⊆ U)
    (hχm_cd : ContDiff ℝ ∞ χm) (hχm_cs : HasCompactSupport χm) (hχm_sub : tsupport χm ⊆ U)
    (hχo_cd : ContDiff ℝ ∞ χo) (hχo_cs : HasCompactSupport χo) (hχo_sub : tsupport χo ⊆ U)
    (hmi : ∃ O : Set (Cn n), IsOpen O ∧ tsupport χi ⊆ O ∧ ∀ z ∈ O, χm z = 1)
    (hom : ∀ z ∈ tsupport χm, χo z = 1)
    {r_prev r : ℝ} (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + ε + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W : PQForm n p q} {δ η : ℝ}, InSmoothH1Closure S p q W →
      0 < δ → 0 < η → η ≤ 1 →
      tanRegDbarEnergy S sys r δ m χi W ≤
        C * (S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χm W) +
          η * gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χm W) +
          (C83.W9.tangentialNormSq sys ε
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm W)).toReal +
          tanRegEnergy S sys (r_prev + ε) δ m χo W + tanRegDbarEnergy S sys r_prev δ m χo W +
          tanRegDbarStarEnergy S sys r_prev δ m χo W + η * tanRegGradEnergy S sys r_prev δ m χo W +
          S.Q1Diag W + η * gradL2NormSq S W) := by
  obtain ⟨Cu, hCu0, hCu⟩ := tanRegEnergy_le_l2NormSq_locFormTanBessel (p := p) (q' := q + 1)
    S sys hU hU_sub hε0 hε1 hχi_cd hχi_cs hχi_sub hχm_cd hχm_cs hχm_sub hχo_cd hχo_cs hχo_sub
    hmi hom hrp0 hr_lo hr_hi m hm
  obtain ⟨CK2, hCK2, hK2⟩ := dbar_locFormTanBessel_commutator S sys hp hq1 hqn hU hU_sub
    hχm_cd hχm_cs hχm_sub hχo_cd hχo_cs hχo_sub hom hε0 hε1 hrp0 hr_lo hr_hi m (by linarith)
  refine ⟨Cu * (2 + 2 * CK2 + 2), by positivity, fun {W δ η} hWcl hδ hη _ => ?_⟩
  set Tw := TangentialBesselOp.locFormTanBessel S sys r δ m χm W with hTw
  have hWdb : C83.W9.MemL2Form S (S.weakDbar W) := (C83.W9.Setting.weakDbar_spec hWcl.1.1).2.1
  have hTWcl : InSmoothH1Closure S p q Tw := locFormTanBessel_inSmoothH1Closure S sys hp hq1 hqn
    hU hU_sub hχm_cd hχm_cs hχm_sub r hδ m (by linarith) hWcl
  have hTWdb : C83.W9.MemL2Form S (S.weakDbar Tw) := (C83.W9.Setting.weakDbar_spec hTWcl.1.1).2.1
  obtain ⟨_, _, hTpkg, _⟩ := TanBesselFixedDelta.locFormTanBessel_l2_package (p := p) (q := q + 1)
    S sys hU hU_sub hχm_cd hχm_cs hχm_sub r m (by linarith) hδ
  have hTdbW : C83.W9.MemL2Form S (TangentialBesselOp.locFormTanBessel S sys r δ m χm (S.weakDbar W)) :=
    (hTpkg _ hWdb).1
  have hbase := hCu hδ (S.weakDbar W) hWdb
  have htri := l2NormSq_le_two_sub hTdbW hTWdb
  have hcomm := hK2 hδ W hWcl
  have hdb_QTw : S.l2NormSq (S.weakDbar Tw) ≤ S.Q1Diag Tw := by
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.dbarStar Tw), S.l2NormSq_nonneg Tw]
  have hdb_QW : S.l2NormSq (S.weakDbar W) ≤ S.Q1Diag W := by
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.dbarStar W), S.l2NormSq_nonneg W]
  have hQTw0 : 0 ≤ S.Q1Diag Tw := Q1Diag_nonneg S Tw
  have hGTw0 : 0 ≤ η * gradL2NormSq S Tw := mul_nonneg hη.le (gradL2NormSq_nonneg S Tw)
  have hτ0 : 0 ≤ (C83.W9.tangentialNormSq sys ε Tw).toReal := ENNReal.toReal_nonneg
  have hE0 : 0 ≤ tanRegEnergy S sys (r_prev + ε) δ m χo W := ENNReal.toReal_nonneg
  have hD10 : 0 ≤ tanRegDbarEnergy S sys r_prev δ m χo W := ENNReal.toReal_nonneg
  have hD20 : 0 ≤ tanRegDbarStarEnergy S sys r_prev δ m χo W := ENNReal.toReal_nonneg
  have hG10 : 0 ≤ η * tanRegGradEnergy S sys r_prev δ m χo W :=
    mul_nonneg hη.le (tanRegGradEnergy_nonneg S sys r_prev δ m χo W)
  have hQW0 : 0 ≤ S.Q1Diag W := Q1Diag_nonneg S W
  have hGW0 : 0 ≤ η * gradL2NormSq S W := mul_nonneg hη.le (gradL2NormSq_nonneg S W)
  set R : ℝ := S.Q1Diag Tw + η * gradL2NormSq S Tw +
    (C83.W9.tangentialNormSq sys ε Tw).toReal +
    tanRegEnergy S sys (r_prev + ε) δ m χo W + tanRegDbarEnergy S sys r_prev δ m χo W +
    tanRegDbarStarEnergy S sys r_prev δ m χo W + η * tanRegGradEnergy S sys r_prev δ m χo W +
    S.Q1Diag W + η * gradL2NormSq S W with hR_def
  have hL_le : commLowerEnergy S sys ε r_prev δ m χo W ≤ R := by
    unfold commLowerEnergy; linarith
  have hinner : S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χm (S.weakDbar W)) +
      tanRegEnergy S sys r_prev δ m χo (S.weakDbar W) + S.l2NormSq (S.weakDbar W) ≤
      (2 + 2 * CK2 + 2) * R := by
    change S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χm (S.weakDbar W)) +
      tanRegDbarEnergy S sys r_prev δ m χo W + S.l2NormSq (S.weakDbar W) ≤ (2 + 2 * CK2 + 2) * R
    have hK2R : CK2 * commLowerEnergy S sys ε r_prev δ m χo W ≤ CK2 * R :=
      mul_le_mul_of_nonneg_left hL_le hCK2.le
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hinner hCu0
  change tanRegEnergy S sys r δ m χi (S.weakDbar W) ≤ Cu * (2 + 2 * CK2 + 2) * R
  nlinarith

/-- **(C3) reduced to (K1) + (K3)**: `∂̄*` at tangential level `r` on `χi`, uniformly in
`δ > 0`, `η ∈ (0,1]` and `W ∈ InSmoothH1Closure S p q`. -/
private lemma tanRegDbarStarEnergy_le_conv {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {χi χm χo : Cn n → ℝ}
    (hχi_cd : ContDiff ℝ ∞ χi) (hχi_cs : HasCompactSupport χi) (hχi_sub : tsupport χi ⊆ U)
    (hχm_cd : ContDiff ℝ ∞ χm) (hχm_cs : HasCompactSupport χm) (hχm_sub : tsupport χm ⊆ U)
    (hχo_cd : ContDiff ℝ ∞ χo) (hχo_cs : HasCompactSupport χo) (hχo_sub : tsupport χo ⊆ U)
    (hmi : ∃ O : Set (Cn n), IsOpen O ∧ tsupport χi ⊆ O ∧ ∀ z ∈ O, χm z = 1)
    (hom : ∀ z ∈ tsupport χm, χo z = 1)
    {r_prev r : ℝ} (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + ε + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W : PQForm n p q} {δ η : ℝ}, InSmoothH1Closure S p q W →
      0 < δ → 0 < η → η ≤ 1 →
      tanRegDbarStarEnergy S sys r δ m χi W ≤
        C * (S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χm W) +
          η * gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χm W) +
          (C83.W9.tangentialNormSq sys ε
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm W)).toReal +
          tanRegEnergy S sys (r_prev + ε) δ m χo W + tanRegDbarEnergy S sys r_prev δ m χo W +
          tanRegDbarStarEnergy S sys r_prev δ m χo W + η * tanRegGradEnergy S sys r_prev δ m χo W +
          S.Q1Diag W + η * gradL2NormSq S W) := by
  obtain ⟨Cu, hCu0, hCu⟩ := tanRegEnergy_le_l2NormSq_locFormTanBessel (p := p) (q' := q - 1)
    S sys hU hU_sub hε0 hε1 hχi_cd hχi_cs hχi_sub hχm_cd hχm_cs hχm_sub hχo_cd hχo_cs hχo_sub
    hmi hom hrp0 hr_lo hr_hi m hm
  obtain ⟨CK3, hCK3, hK3⟩ := dbarStar_locFormTanBessel_commutator S sys hp hq1 hqn hU hU_sub
    hχm_cd hχm_cs hχm_sub hχo_cd hχo_cs hχo_sub hom hε0 hε1 hrp0 hr_lo hr_hi m (by linarith)
  refine ⟨Cu * (2 + 2 * CK3 + 2), by positivity, fun {W δ η} hWcl hδ hη _ => ?_⟩
  set Tw := TangentialBesselOp.locFormTanBessel S sys r δ m χm W with hTw
  have hdsL2 : ∀ {u : PQForm n p q}, u ∈ C83.W9.DomQ S p q → C83.W9.MemL2Form S (S.dbarStar u) :=
    fun {u} hu => by
      have hs := (C83.W9.Setting.dbarStar_spec hu.2).2.2
      rw [if_pos hq1] at hs
      exact hs.1
  have hWds : C83.W9.MemL2Form S (S.dbarStar W) := hdsL2 hWcl.1
  have hTWcl : InSmoothH1Closure S p q Tw := locFormTanBessel_inSmoothH1Closure S sys hp hq1 hqn
    hU hU_sub hχm_cd hχm_cs hχm_sub r hδ m (by linarith) hWcl
  have hTWds : C83.W9.MemL2Form S (S.dbarStar Tw) := hdsL2 hTWcl.1
  obtain ⟨_, _, hTpkg, _⟩ := TanBesselFixedDelta.locFormTanBessel_l2_package (p := p) (q := q - 1)
    S sys hU hU_sub hχm_cd hχm_cs hχm_sub r m (by linarith) hδ
  have hTdsW : C83.W9.MemL2Form S (TangentialBesselOp.locFormTanBessel S sys r δ m χm (S.dbarStar W)) :=
    (hTpkg _ hWds).1
  have hbase := hCu hδ (S.dbarStar W) hWds
  have htri := l2NormSq_le_two_sub hTdsW hTWds
  have hcomm := hK3 hδ W hWcl
  have hds_QTw : S.l2NormSq (S.dbarStar Tw) ≤ S.Q1Diag Tw := by
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.weakDbar Tw), S.l2NormSq_nonneg Tw]
  have hds_QW : S.l2NormSq (S.dbarStar W) ≤ S.Q1Diag W := by
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith [S.l2NormSq_nonneg (S.weakDbar W), S.l2NormSq_nonneg W]
  have hQTw0 : 0 ≤ S.Q1Diag Tw := Q1Diag_nonneg S Tw
  have hGTw0 : 0 ≤ η * gradL2NormSq S Tw := mul_nonneg hη.le (gradL2NormSq_nonneg S Tw)
  have hτ0 : 0 ≤ (C83.W9.tangentialNormSq sys ε Tw).toReal := ENNReal.toReal_nonneg
  have hE0 : 0 ≤ tanRegEnergy S sys (r_prev + ε) δ m χo W := ENNReal.toReal_nonneg
  have hD10 : 0 ≤ tanRegDbarEnergy S sys r_prev δ m χo W := ENNReal.toReal_nonneg
  have hD20 : 0 ≤ tanRegDbarStarEnergy S sys r_prev δ m χo W := ENNReal.toReal_nonneg
  have hG10 : 0 ≤ η * tanRegGradEnergy S sys r_prev δ m χo W :=
    mul_nonneg hη.le (tanRegGradEnergy_nonneg S sys r_prev δ m χo W)
  have hQW0 : 0 ≤ S.Q1Diag W := Q1Diag_nonneg S W
  have hGW0 : 0 ≤ η * gradL2NormSq S W := mul_nonneg hη.le (gradL2NormSq_nonneg S W)
  set R : ℝ := S.Q1Diag Tw + η * gradL2NormSq S Tw +
    (C83.W9.tangentialNormSq sys ε Tw).toReal +
    tanRegEnergy S sys (r_prev + ε) δ m χo W + tanRegDbarEnergy S sys r_prev δ m χo W +
    tanRegDbarStarEnergy S sys r_prev δ m χo W + η * tanRegGradEnergy S sys r_prev δ m χo W +
    S.Q1Diag W + η * gradL2NormSq S W with hR_def
  have hL_le : commLowerEnergy S sys ε r_prev δ m χo W ≤ R := by
    unfold commLowerEnergy; linarith
  have hinner : S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χm (S.dbarStar W)) +
      tanRegEnergy S sys r_prev δ m χo (S.dbarStar W) + S.l2NormSq (S.dbarStar W) ≤
      (2 + 2 * CK3 + 2) * R := by
    change S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χm (S.dbarStar W)) +
      tanRegDbarStarEnergy S sys r_prev δ m χo W + S.l2NormSq (S.dbarStar W) ≤ (2 + 2 * CK3 + 2) * R
    have hK3R : CK3 * commLowerEnergy S sys ε r_prev δ m χo W ≤ CK3 * R :=
      mul_le_mul_of_nonneg_left hL_le hCK3.le
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hinner hCu0
  change tanRegEnergy S sys r δ m χi (S.dbarStar W) ≤ Cu * (2 + 2 * CK3 + 2) * R
  nlinarith

/-- **(C4) reduced to (K1) + (K4)**: `η`-weighted gradient at tangential level `r` on `χi`,
uniformly in `δ > 0`, `η ∈ (0,1]` and `W ∈ InSmoothH1Closure S p q`. -/
private lemma tanRegGradEnergy_le_conv {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {χi χm χo : Cn n → ℝ}
    (hχi_cd : ContDiff ℝ ∞ χi) (hχi_cs : HasCompactSupport χi) (hχi_sub : tsupport χi ⊆ U)
    (hχm_cd : ContDiff ℝ ∞ χm) (hχm_cs : HasCompactSupport χm) (hχm_sub : tsupport χm ⊆ U)
    (hχo_cd : ContDiff ℝ ∞ χo) (hχo_cs : HasCompactSupport χo) (hχo_sub : tsupport χo ⊆ U)
    (hmi : ∃ O : Set (Cn n), IsOpen O ∧ tsupport χi ⊆ O ∧ ∀ z ∈ O, χm z = 1)
    (hom : ∀ z ∈ tsupport χm, χo z = 1)
    {r_prev r : ℝ} (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + ε + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {W : PQForm n p q} {δ η : ℝ}, InSmoothH1Closure S p q W →
      0 < δ → 0 < η → η ≤ 1 →
      η * tanRegGradEnergy S sys r δ m χi W ≤
        C * (S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χm W) +
          η * gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χm W) +
          (C83.W9.tangentialNormSq sys ε
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm W)).toReal +
          tanRegEnergy S sys (r_prev + ε) δ m χo W + tanRegDbarEnergy S sys r_prev δ m χo W +
          tanRegDbarStarEnergy S sys r_prev δ m χo W + η * tanRegGradEnergy S sys r_prev δ m χo W +
          S.Q1Diag W + η * gradL2NormSq S W) := by
  obtain ⟨Cu, hCu0, hCu⟩ := tanRegEnergy_le_l2NormSq_locFormTanBessel (p := p) (q' := q)
    S sys hU hU_sub hε0 hε1 hχi_cd hχi_cs hχi_sub hχm_cd hχm_cs hχm_sub hχo_cd hχo_cs hχo_sub
    hmi hom hrp0 hr_lo hr_hi m hm
  obtain ⟨CK4, hCK4, hK4⟩ := partialDirWeak_locFormTanBessel_commutator S sys hp hq1 hqn hU hU_sub
    hχm_cd hχm_cs hχm_sub hχo_cd hχo_cs hχo_sub hom hε0 hε1 hrp0 hr_lo hr_hi m (by linarith)
  refine ⟨Cu * (2 + 2 * (2 * n : ℝ) * CK4 + 2), by positivity, fun {W δ η} hWcl hδ hη hη1 => ?_⟩
  set Tw := TangentialBesselOp.locFormTanBessel S sys r δ m χm W with hTw
  have hTWcl : InSmoothH1Closure S p q Tw := locFormTanBessel_inSmoothH1Closure S sys hp hq1 hqn
    hU hU_sub hχm_cd hχm_cs hχm_sub r hδ m (by linarith) hWcl
  obtain ⟨_, _, hTpkg, _⟩ := TanBesselFixedDelta.locFormTanBessel_l2_package (p := p) (q := q)
    S sys hU hU_sub hχm_cd hχm_cs hχm_sub r m (by linarith) hδ
  have hdkL2 : ∀ {u : PQForm n p q}, InSmoothH1Closure S p q u → ∀ k : Fin (2 * n),
      C83.W9.MemL2Form S (partialDirWeak S u k) := fun {u} hu k => by
    unfold partialDirWeak
    rw [dif_pos (hu.2.1 k)]
    exact (hu.2.1 k).choose_spec.2.1
  have hterm : ∀ k : Fin (2 * n),
      tanRegEnergy S sys r δ m χi (partialDirWeak S W k) ≤
        Cu * (2 * S.l2NormSq (partialDirWeak S Tw k) +
          2 * (CK4 * (tanRegGradEnergy S sys r_prev δ m χo W +
            commLowerEnergy S sys ε r_prev δ m χo W + gradL2NormSq S W)) +
          tanRegEnergy S sys r_prev δ m χo (partialDirWeak S W k) +
          S.l2NormSq (partialDirWeak S W k)) := by
    intro k
    have hWk := hdkL2 hWcl k
    have hTWk := hdkL2 hTWcl k
    have hTWk' := (hTpkg _ hWk).1
    have hbase := hCu hδ (partialDirWeak S W k) hWk
    have htri := l2NormSq_le_two_sub hTWk' hTWk
    have hcomm := hK4 hδ W hWcl k
    refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hCu0)
    linarith
  have hsum : tanRegGradEnergy S sys r δ m χi W ≤
      Cu * (2 * gradL2NormSq S Tw +
        2 * (2 * n : ℝ) * (CK4 * (tanRegGradEnergy S sys r_prev δ m χo W +
          commLowerEnergy S sys ε r_prev δ m χo W + gradL2NormSq S W)) +
        tanRegGradEnergy S sys r_prev δ m χo W + gradL2NormSq S W) := by
    change ∑ k : Fin (2 * n), tanRegEnergy S sys r δ m χi (partialDirWeak S W k) ≤ _
    refine (Finset.sum_le_sum fun k _ => hterm k).trans_eq ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    change 2 * gradL2NormSq S Tw +
      (2 * n : ℝ) * (2 * (CK4 * (tanRegGradEnergy S sys r_prev δ m χo W +
        commLowerEnergy S sys ε r_prev δ m χo W + gradL2NormSq S W))) +
      tanRegGradEnergy S sys r_prev δ m χo W + gradL2NormSq S W = _
    ring
  have hQTw0 : 0 ≤ S.Q1Diag Tw := Q1Diag_nonneg S Tw
  have hGTw0 : 0 ≤ η * gradL2NormSq S Tw := mul_nonneg hη.le (gradL2NormSq_nonneg S Tw)
  have hτ0 : 0 ≤ (C83.W9.tangentialNormSq sys ε Tw).toReal := ENNReal.toReal_nonneg
  have hE0 : 0 ≤ tanRegEnergy S sys (r_prev + ε) δ m χo W := ENNReal.toReal_nonneg
  have hD10 : 0 ≤ tanRegDbarEnergy S sys r_prev δ m χo W := ENNReal.toReal_nonneg
  have hD20 : 0 ≤ tanRegDbarStarEnergy S sys r_prev δ m χo W := ENNReal.toReal_nonneg
  have hG10 : 0 ≤ η * tanRegGradEnergy S sys r_prev δ m χo W :=
    mul_nonneg hη.le (tanRegGradEnergy_nonneg S sys r_prev δ m χo W)
  have hQW0 : 0 ≤ S.Q1Diag W := Q1Diag_nonneg S W
  have hGW0 : 0 ≤ η * gradL2NormSq S W := mul_nonneg hη.le (gradL2NormSq_nonneg S W)
  set R : ℝ := S.Q1Diag Tw + η * gradL2NormSq S Tw +
    (C83.W9.tangentialNormSq sys ε Tw).toReal +
    tanRegEnergy S sys (r_prev + ε) δ m χo W + tanRegDbarEnergy S sys r_prev δ m χo W +
    tanRegDbarStarEnergy S sys r_prev δ m χo W + η * tanRegGradEnergy S sys r_prev δ m χo W +
    S.Q1Diag W + η * gradL2NormSq S W with hR_def
  have hηsum := mul_le_mul_of_nonneg_left hsum hη.le
  have hinner : η * (2 * gradL2NormSq S Tw +
        2 * (2 * n : ℝ) * (CK4 * (tanRegGradEnergy S sys r_prev δ m χo W +
          commLowerEnergy S sys ε r_prev δ m χo W + gradL2NormSq S W)) +
        tanRegGradEnergy S sys r_prev δ m χo W + gradL2NormSq S W) ≤
      (2 + 2 * (2 * n : ℝ) * CK4 + 2) * R := by
    have hcoef : 0 ≤ 2 * (2 * n : ℝ) * CK4 := by positivity
    have hK4R : 2 * (2 * n : ℝ) * CK4 *
        (η * tanRegGradEnergy S sys r_prev δ m χo W +
          η * commLowerEnergy S sys ε r_prev δ m χo W + η * gradL2NormSq S W) ≤
        2 * (2 * n : ℝ) * CK4 * R := by
      refine mul_le_mul_of_nonneg_left ?_ hcoef
      have h1 : η * commLowerEnergy S sys ε r_prev δ m χo W ≤
          commLowerEnergy S sys ε r_prev δ m χo W :=
        mul_le_of_le_one_left (commLowerEnergy_nonneg S sys ε r_prev δ m χo W) hη1
      have hL_eq : commLowerEnergy S sys ε r_prev δ m χo W =
          tanRegEnergy S sys (r_prev + ε) δ m χo W + tanRegDbarEnergy S sys r_prev δ m χo W +
          tanRegDbarStarEnergy S sys r_prev δ m χo W + S.Q1Diag W := rfl
      linarith
    nlinarith
  have hmul := mul_le_mul_of_nonneg_left hinner hCu0
  nlinarith

set_option maxHeartbeats 1000000 in
open MeasureTheory in
/-- One half-step `r_prev ↦ r ≤ r_prev + ε / 2` of the tangential bootstrap, shrinking the cutoff
from `χo` to `χi`. -/
private lemma stage_step {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε Csub : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε Csub) (hε1 : ε ≤ 1)
    {α : PQForm n p q} (hα : C83.W9.MemL2Form S α) {W_reg : ℝ → PQForm n p q}
    (hreg : RegProps S α W_reg)
    (hreg_cl : ∀ {η : ℝ}, 0 < η → η ≤ 1 → InSmoothH1Closure S p q (W_reg η))
    (hcomm : CommProps S sys U ε Csub α W_reg)
    {V : Set (Cn n)} (hV : IsOpen V) (hVU : V ⊆ U) {s : ℝ} (hs : 0 ≤ s)
    (hα_loc : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => ψ z • α z))
    {χo χi : Cn n → ℝ}
    (hχo_cd : ContDiff ℝ ∞ χo) (hχo_cs : HasCompactSupport χo) (hχo_sub : tsupport χo ⊆ V)
    (hχi_cd : ContDiff ℝ ∞ χi) (hχi_cs : HasCompactSupport χi) (hχi_sub : tsupport χi ⊆ V)
    (hnest : ∃ O : Set (Cn n), IsOpen O ∧ tsupport χi ⊆ O ∧ ∀ z ∈ O, χo z = 1)
    {r_prev r : ℝ} (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (hrs : r ≤ s + ε) (m : ℕ) (hm : r + ε + 2 ≤ (2 * m : ℝ))
    (hP : StageBound S sys W_reg ε r_prev m χo) :
    StageBound S sys W_reg ε r m χi := by
  classical
  have hCsub : 0 < Csub := hsub.2.2.2.2.1
  obtain ⟨M, hM⟩ := hP
  obtain ⟨O, hO, hiO, hO1⟩ := hnest
  -- intermediate cutoff `χm ≡ 1` near `tsupport χi`, supported where `χo ≡ 1`
  obtain ⟨χm, hχm_cd, hχm_cs, hχm_ts, -, Om, hOm, hiOm, hOm1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hχi_cs.isCompact (hO.inter hV)
      (Set.subset_inter hiO hχi_sub)
  have hχo_eq : ∀ z ∈ tsupport χm, χo z = 1 := fun z hz => hO1 z (hχm_ts hz).1
  obtain ⟨Ccomm, hCcomm, hcb⟩ := hcomm χm χo hχm_cd hχm_cs
    (hχm_ts.trans (Set.inter_subset_right.trans hVU)) hχo_cd hχo_cs (hχo_sub.trans hVU)
    hχo_eq m hrp0 hr_lo hr_hi (by linarith)
  -- Step 1 (duality pairing): `|⟨T α, T W_η⟩_g| ≲ ‖χo α‖_{H^{r - ε}} |||T W_η|||_ε` with
  -- `r - ε ≤ s`, uniformly in `δ > 0`.
  have hpair : ∃ Cα : ℝ, 0 ≤ Cα ∧ ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
      C83.W9.tangentialNormSq sys ε
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) < ⊤ →
      |(S.l2Inner (TangentialBesselOp.locFormTanBessel S sys r δ m χm α)
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))).re| ≤
        Cα * Real.sqrt ((C83.W9.tangentialNormSq sys ε
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))).toReal +
          S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))) := by
    obtain ⟨-, -, -, hε0, -, -, hU_sub, -⟩ := id hsub
    have hχm_V : tsupport χm ⊆ V := hχm_ts.trans Set.inter_subset_right
    have hχm_sub : tsupport χm ⊆ sys.Uc := hχm_V.trans (hVU.trans hU_sub)
    have hm' : r ≤ (2 * m : ℝ) := by linarith
    -- (P3) the chart multiplier `φ = κ̃ · χ̃m`
    obtain ⟨hφ_cd, hφ_cs⟩ :=
      chartLift_props sys sys.contDiffOn_tildeKappa hχm_cd hχm_cs hχm_sub
    obtain ⟨-, hmul⟩ := (C83.W9.multFixed S.hn ε).1 (chartLift sys sys.tildeKappa χm) hφ_cd hφ_cs
    set c : ℝ := (2 : ℝ) ^ (|ε| / 2 : ℝ) * C83.W9.multBeta ε (chartLift sys sys.tildeKappa χm)
      with hc_def
    have hc0 : 0 ≤ c := mul_nonneg (by positivity) ENNReal.toReal_nonneg
    obtain ⟨hl1_cd, hl1_cs⟩ :=
      chartLift_props sys (k := fun _ => (1 : ℝ)) contDiffOn_const hχm_cd hχm_cs hχm_sub
    -- data of `α`: chart `L²` and (P5) tangential finiteness at order `r - ε ≤ s`
    obtain ⟨Kc, -, hKc⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχm_cd hχm_cs hχm_sub
    obtain ⟨hαmem, -⟩ := hKc α hα
    have hfinα : ∀ a : FormIdx n p q, C83.W9.scalarTangentialNormSq (-ε + r)
        (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2) < ⊤ := fun a =>
      lt_of_le_of_lt (C83.W9.scalarTangentialNormSq_mono (by linarith) _)
        (tangential_lt_top_of_memHs S sys hV (hVU.trans hU_sub) hs hα hα_loc hχm_cd hχm_cs
          hχm_V a)
    refine ⟨c * ∑ a : FormIdx n p q, Real.sqrt (C83.W9.scalarTangentialNormSq (-ε + r)
        (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)).toReal,
      mul_nonneg hc0 (Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _), ?_⟩
    intro η δ hη hη1 hδ htop
    have hWL2 : C83.W9.MemL2Form S (W_reg η) :=
      (C83.W9.Setting.weakDbar_spec (hreg hη hη1).1.1).1
    obtain ⟨hWmem, -⟩ := hKc (W_reg η) hWL2
    have hΛW : ∀ a : FormIdx n p q, MemLp (TangentialBesselOp.tanBesselL2 r δ m
        (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • W_reg η z) a.1 a.2)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a =>
      (memLp_tanBesselL2_halfSpace r m hm' hδ (hWmem a.1 a.2).1).1
    have hΛα : ∀ a : FormIdx n p q, MemLp (TangentialBesselOp.tanBesselL2 r δ m
        (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a =>
      (memLp_tanBesselL2_halfSpace r m hm' hδ (hαmem a.1 a.2).1).1
    -- chart description of `(T W)~_a` on `{y.2 ≤ 0}`
    have hTw_tc : ∀ a : FormIdx n p q, ∀ y : C87.ChartSpace n, y.2 ≤ 0 →
        C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))
          a.1 a.2 y = chartLift sys (fun _ => (1 : ℝ)) χm y *
          TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • W_reg η z) a.1 a.2) y := by
      intro a y hy
      by_cases hyU : y ∈ sys.Ψ '' sys.Uc
      · have hz : sys.Ψinv y ∈ sys.Uc := by
          rcases hyU with ⟨z, hz, rfl⟩
          rwa [sys.left_inv z hz]
        have hΨ : sys.Ψ (sys.Ψinv y) = y := by
          rcases hyU with ⟨z, hz', rfl⟩
          rw [sys.left_inv z hz']
        have e1 : C83.W9.tildeCoeff sys
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2 y =
            sys.coeffIJ (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2
              (sys.Ψinv y) := by
          unfold C83.W9.tildeCoeff
          exact if_pos ⟨hyU, hy⟩
        have e2 : chartLift sys (fun _ => (1 : ℝ)) χm y = ((1 * χm (sys.Ψinv y) : ℝ) : ℂ) := by
          unfold chartLift
          exact if_pos hyU
        rw [e1, e2]
        dsimp only [TangentialBesselOp.locFormTanBessel]
        rw [coeffIJ_ofCoeff_pqForm' sys hz]
        simp only [hz, ↓reduceIte, hΨ, one_mul]
      · have e1 : C83.W9.tildeCoeff sys
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2 y = 0 := by
          unfold C83.W9.tildeCoeff
          exact if_neg fun h => hyU h.1
        have e2 : chartLift sys (fun _ => (1 : ℝ)) χm y = 0 := by
          unfold chartLift
          exact if_neg hyU
        rw [e1, e2, zero_mul]
    have hTwmem : ∀ a : FormIdx n p q, MemLp (C83.W9.tildeCoeff sys
        (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a =>
      (memLp_smooth_mul hl1_cd hl1_cs (hΛW a)).ae_eq
        (ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n) fun y hy =>
          (hTw_tc a y (le_of_lt hy)).symm)
    have hhmem : ∀ a : FormIdx n p q, MemLp (fun y => chartLift sys sys.tildeKappa χm y *
        C83.W9.tildeCoeff sys (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))
          a.1 a.2 y) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun a =>
      memLp_smooth_mul hφ_cd hφ_cs (hTwmem a)
    -- (P1) chart formula
    rw [l2Inner_locFormTanBessel_chart S sys hχm_cd hχm_cs hχm_sub r hδ m hm' hα hhmem]
    set X : ℝ := (C83.W9.tangentialNormSq sys ε
      (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))).toReal with hX_def
    have hHalf := volume_restrict_halfSpace_eq n
    -- per-component bound: (P2) duality, (P4) `TanBesselSlice`, (P3), single summand of `|||T W|||_ε²`
    have hterm : ∀ a : FormIdx n p q,
        ‖∫ y in C83.W9.HalfSpaceOpen n, TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2) y *
          starRingEnd ℂ (chartLift sys sys.tildeKappa χm y * C83.W9.tildeCoeff sys
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2 y)‖ ≤
          Real.sqrt (C83.W9.scalarTangentialNormSq (-ε + r)
            (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)).toReal *
            (c * Real.sqrt X) := by
      intro a
      have hF : MemLp (TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)) 2
          (volume.restrict (C83.W9.HalfSpace n)) := by rw [hHalf]; exact hΛα a
      have hG : MemLp (fun y => chartLift sys sys.tildeKappa χm y * C83.W9.tildeCoeff sys
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2 y) 2
          (volume.restrict (C83.W9.HalfSpace n)) := by rw [hHalf]; exact hhmem a
      have hf : MemLp (C83.W9.tildeCoeff sys
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2) 2
          (volume.restrict (C83.W9.HalfSpace n)) := by rw [hHalf]; exact hTwmem a
      have hd := ((W9FourierBasicDuality.duality_and_symmetry (n := n) 0 _ _ hF hG).1 (-ε)).1
      rw [neg_neg, hHalf] at hd
      have hP4 := TanBesselSlice.scalarTangentialNormSq_tanBesselL2_le (-ε) r m hm' hδ
        (hαmem a.1 a.2).1
      have hP3 := hmul _ hf
      have hsingle : C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2) ≤
          C83.W9.tangentialNormSq sys ε
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) := by
        have key : ∀ g : MultiIdx n p → MultiIdx n q → ENNReal,
            g a.1 a.2 ≤ ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, g I J := fun g =>
          (Finset.single_le_sum (f := fun J => g a.1 J) (fun _ _ => zero_le)
            (Finset.mem_univ a.2)).trans
          (Finset.single_le_sum (f := fun I => ∑ J : MultiIdx n q, g I J) (fun _ _ => zero_le)
            (Finset.mem_univ a.1))
        exact key fun I J => C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) I J)
      unfold C83.W9.scalarTangentialNorm at hd hP3
      have h1 : (C83.W9.scalarTangentialNormSq (-ε) (TangentialBesselOp.tanBesselL2 r δ m
          (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2))) ^ (1 / 2 : ℝ) ≤
          (C83.W9.scalarTangentialNormSq (-ε + r)
            (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hP4 (by norm_num)
      have h2 : (C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2)) ^ (1 / 2 : ℝ) ≤
          (C83.W9.tangentialNormSq sys ε
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow hsingle (by norm_num)
      have hall := hd.trans (mul_le_mul' h1 (hP3.trans (mul_le_mul' le_rfl h2)))
      have hne : (C83.W9.scalarTangentialNormSq (-ε + r)
            (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal c * (C83.W9.tangentialNormSq sys ε
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))) ^ (1 / 2 : ℝ)) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (hfinα a).ne)
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) htop.ne))
      have hreal := ENNReal.toReal_mono hne hall
      rw [ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul, ENNReal.toReal_mul,
        ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hc0,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hreal
      exact hreal
    rw [Complex.re_sum]
    have hX0 : 0 ≤ X := ENNReal.toReal_nonneg
    have hl2 : 0 ≤ S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) :=
      S.l2NormSq_nonneg _
    have hsqrt : Real.sqrt X ≤ Real.sqrt (X +
        S.l2NormSq (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η))) :=
      Real.sqrt_le_sqrt (by linarith)
    have hS0 : 0 ≤ c * ∑ a : FormIdx n p q, Real.sqrt (C83.W9.scalarTangentialNormSq (-ε + r)
        (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)).toReal :=
      mul_nonneg hc0 (Finset.sum_nonneg fun a _ => Real.sqrt_nonneg _)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => (Complex.abs_re_le_norm _).trans (hterm a)).trans ?_
    calc ∑ a : FormIdx n p q, Real.sqrt (C83.W9.scalarTangentialNormSq (-ε + r)
            (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)).toReal *
            (c * Real.sqrt X)
        = (c * ∑ a : FormIdx n p q, Real.sqrt (C83.W9.scalarTangentialNormSq (-ε + r)
            (C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • α z) a.1 a.2)).toReal) *
            Real.sqrt X := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsqrt hS0
  -- Step 3 (conversion back to the regularized energies on the smaller cutoff `χi`):
  -- uses `χm ≡ 1` near `tsupport χi`, the composition `Λ^ε Λ^r_δ = Λ^{r+ε}_δ`, the tangential
  -- commutator bounds (one tangential order lost, `r - 1 + ε ≤ r_prev + ε`), the stage bound
  -- `hM` on `χo`, and non-characteristic recovery of the normal derivative in `[∂̄, T]`.
  have hconvert : ∀ B : ℝ, (∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
      S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) +
        η * gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) ≤
          B) →
      StageBound S sys W_reg ε r m χi := by
    intro B hB
    -- (C1) tangential order `r + ε` on `χi`: `χm ≡ 1` near `tsupport χi`, the composition
    -- `Λ^ε Λ^r_δ = Λ^{r+ε}_δ` (symbol identity `⟨ξ⟩^ε σ_{r,δ} = σ_{r+ε,δ}`), and the cutoff
    -- commutator `[χi, Λ^r_δ]` of tangential order `r - 1 + ε ≤ r_prev + ε` (bounded by the
    -- stage-`r_prev` energy on `χo`).
    have hC1 : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
        tanRegEnergy S sys (r + ε) δ m χi (W_reg η) ≤
          C * convRHS S sys (W_reg η) ε r_prev r δ η m χm χo := by
      obtain ⟨-, -, -, hε0, -, -, hU_sub, -⟩ := id hsub
      have hχi_U : tsupport χi ⊆ sys.Uc := hχi_sub.trans (hVU.trans hU_sub)
      have hχm_U : tsupport χm ⊆ sys.Uc :=
        hχm_ts.trans (Set.inter_subset_right.trans (hVU.trans hU_sub))
      have hχo_U : tsupport χo ⊆ sys.Uc := hχo_sub.trans (hVU.trans hU_sub)
      have hrm : r ≤ (2 * m : ℝ) := by linarith
      have hrεm : r + ε ≤ (2 * m : ℝ) := by linarith
      have hpm : r_prev + ε ≤ (2 * m : ℝ) := by linarith
      have hpm' : r_prev ≤ (2 * m : ℝ) := by linarith
      have hs₁m : r - 1 + ε ≤ (2 * m : ℝ) := by linarith
      have hs₁p : r - 1 + ε ≤ r_prev + ε := by linarith
      have hs₂p : r - 1 + ε - 1 ≤ r_prev + ε := by linarith
      have hHalf := volume_restrict_halfSpace_eq n
      -- cutoff identities `χi χm = χi`, `χm χo = χm`
      have him : ∀ z, χi z * χm z = χi z := by
        intro z
        by_cases hz : χi z = 0
        · rw [hz, zero_mul]
        · rw [hOm1 z (hiOm (subset_tsupport _ hz)), mul_one]
      have hmo : ∀ z, χm z * χo z = χm z := by
        intro z
        by_cases hz : χm z = 0
        · rw [hz, zero_mul]
        · rw [hχo_eq z (subset_tsupport _ hz), mul_one]
      -- chart cutoffs `χ̃i`, `χ̃m` and the `(η, δ)`-independent constants
      obtain ⟨hi_cd, hi_cs⟩ :=
        chartLift_props sys (k := fun _ => (1 : ℝ)) contDiffOn_const hχi_cd hχi_cs hχi_U
      obtain ⟨hm_cd, hm_cs⟩ :=
        chartLift_props sys (k := fun _ => (1 : ℝ)) contDiffOn_const hχm_cd hχm_cs hχm_U
      obtain ⟨-, hmul_i⟩ := (C83.W9.multFixed S.hn ε).1 _ hi_cd hi_cs
      obtain ⟨-, hmul_m⟩ := (C83.W9.multFixed S.hn ε).1 _ hm_cd hm_cs
      set ki : ℝ := (2 : ℝ) ^ (|ε| / 2 : ℝ) *
        C83.W9.multBeta ε (chartLift sys (fun _ => (1 : ℝ)) χi) with hki
      have hki0 : 0 ≤ ki := mul_nonneg (by positivity) ENNReal.toReal_nonneg
      obtain ⟨CK, hCK0, hCK⟩ :=
        TanBesselCommEps.tanBessel_commutator_tangential_bound r ε m hrm hε0.le hε1 hi_cd hi_cs
      obtain ⟨CL, hCL0, hCL⟩ := lintegral_tanBesselL2_mul_le (r - 1 + ε) m hs₁m hm_cd hm_cs
      obtain ⟨Km, hKm0, hKm⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχm_cd hχm_cs hχm_U
      obtain ⟨Ko, hKo0, hKo⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχo_cd hχo_cs hχo_U
      obtain ⟨Ki, -, hKi⟩ := tildeCoeff_cutoff_bound (p := p) S sys hχi_cd hχi_cs hχi_U
      refine ⟨2 * ki ^ 2 + 2 * CK * (2 * CL) + 2 * CK * (CL * Ko + Km), by positivity,
        fun {η δ} hη hη1 hδ => ?_⟩
      have hWL2 : C83.W9.MemL2Form S (W_reg η) :=
        (C83.W9.Setting.weakDbar_spec (hreg hη hη1).1.1).1
      obtain ⟨hmemi, -⟩ := hKi (W_reg η) hWL2
      obtain ⟨hmemm, hLm⟩ := hKm (W_reg η) hWL2
      obtain ⟨hmemo, hLo⟩ := hKo (W_reg η) hWL2
      -- per-component bound (`a` a frame index)
      have hcomp : ∀ a : FormIdx n p q,
          C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys
              (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2) < ⊤ ∧
          C83.W9.scalarTangentialNormSq ε (TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χi z : ℂ) • W_reg η z) a.1 a.2)) ≤
            2 * ENNReal.ofReal ki ^ 2 * C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys
              (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2) +
            2 * ENNReal.ofReal CK * (ENNReal.ofReal CL *
              (2 * (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 (r_prev + ε)
                  δ m (C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • W_reg η z) a.1 a.2) y‖ₑ ^ 2) +
                (∫⁻ y in C83.W9.HalfSpaceOpen n,
                  ‖C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • W_reg η z) a.1 a.2 y‖ₑ ^ 2)) +
              (∫⁻ y in C83.W9.HalfSpaceOpen n,
                ‖C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • W_reg η z) a.1 a.2 y‖ₑ ^ 2)) := by
        intro a
        obtain ⟨um, hum⟩ : ∃ f, f = C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • W_reg η z)
            a.1 a.2 := ⟨_, rfl⟩
        obtain ⟨uo, huo⟩ : ∃ f, f = C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • W_reg η z)
            a.1 a.2 := ⟨_, rfl⟩
        obtain ⟨ci, hci⟩ : ∃ f, f = chartLift sys (fun _ => (1 : ℝ)) χi := ⟨_, rfl⟩
        obtain ⟨cm, hcm⟩ : ∃ f, f = chartLift sys (fun _ => (1 : ℝ)) χm := ⟨_, rfl⟩
        obtain ⟨Tw, hTw⟩ : ∃ f, f = C83.W9.tildeCoeff sys
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2 := ⟨_, rfl⟩
        rw [← hum, ← huo, ← hTw]
        have hum_mem : MemLp um 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
          rw [hum]; exact (hmemm a.1 a.2).1
        have huo_mem : MemLp uo 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
          rw [huo]; exact (hmemo a.1 a.2).1
        have hui : C83.W9.tildeCoeff sys (fun z => (χi z : ℂ) • W_reg η z) a.1 a.2 =
            fun y => ci y * um y := by
          rw [hum, hci]; exact tildeCoeff_cutoff_mul sys him (W_reg η) a.1 a.2
        have hum_eq : um = fun y => cm y * uo y := by
          rw [hum, huo, hcm]; exact tildeCoeff_cutoff_mul sys hmo (W_reg η) a.1 a.2
        have hci_cd : ContDiff ℝ ∞ ci := by rw [hci]; exact hi_cd
        have hci_cs : HasCompactSupport ci := by rw [hci]; exact hi_cs
        have hcm_cd : ContDiff ℝ ∞ cm := by rw [hcm]; exact hm_cd
        have hcm_cs : HasCompactSupport cm := by rw [hcm]; exact hm_cs
        have hcicm : ∀ y, ci y * cm y = ci y := by
          intro y; rw [hci, hcm]; exact chartLift_one_mul sys him y
        -- chart description of `(T W)~_a` on `{y.2 ≤ 0}`
        have hTw_tc : ∀ y : C87.ChartSpace n, y.2 ≤ 0 →
            Tw y = cm y * TangentialBesselOp.tanBesselL2 r δ m um y := by
          intro y hy
          rw [hTw, TanBesselSlice.tildeCoeff_locFormTanBessel, hcm, hum]
          by_cases hyU : y ∈ sys.Ψ '' sys.Uc
          · rw [if_pos ⟨hyU, hy⟩]
            unfold chartLift
            rw [if_pos hyU, one_mul]
          · rw [if_neg fun h => hyU h.1]
            unfold chartLift
            rw [if_neg hyU, zero_mul]
        have hΛum : MemLp (TangentialBesselOp.tanBesselL2 r δ m um) 2
            (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
          (memLp_tanBesselL2_halfSpace r m hrm hδ hum_mem).1
        have hTw_mem : MemLp Tw 2 (volume.restrict (C83.W9.HalfSpace n)) := by
          rw [hHalf]
          exact (memLp_smooth_mul hcm_cd hcm_cs hΛum).ae_eq
            (ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n) fun y hy =>
              (hTw_tc y (le_of_lt hy)).symm)
        -- finiteness of `|||(T W)~_a|||_ε` at fixed `δ`
        have hfin : C83.W9.scalarTangentialNormSq ε Tw < ⊤ := by
          have e1 : C83.W9.scalarTangentialNormSq ε Tw = C83.W9.scalarTangentialNormSq ε
              (fun y => cm y * TangentialBesselOp.tanBesselL2 r δ m um y) :=
            scalarTangentialNormSq_congr_nonpos hTw_tc
          have h1 := hmul_m (TangentialBesselOp.tanBesselL2 r δ m um) (by rw [hHalf]; exact hΛum)
          rw [← hcm] at h1
          have h2 := pow_le_pow_left₀ zero_le h1 2
          rw [C83.W9.sq_scalarTangentialNorm, mul_pow, C83.W9.sq_scalarTangentialNorm,
            ← TanBesselSlice.lintegral_tanBesselL2_add_eq r ε m hrm hrεm hδ hum_mem] at h2
          rw [e1]
          exact lt_of_le_of_lt h2 (ENNReal.mul_lt_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top).lt_top
            (tanBesselL2_halfSpace_facts hrεm hδ hum_mem).2)
        refine ⟨hfin, ?_⟩
        -- (S1) split `Λ(χ̃i ũm) = χ̃i Λ ũm + [Λ, χ̃i] ũm`
        have hA : MemLp (fun y => ci y * TangentialBesselOp.tanBesselL2 r δ m um y) 2
            (volume.restrict (C83.W9.HalfSpace n)) := by
          rw [hHalf]; exact memLp_smooth_mul hci_cd hci_cs hΛum
        have hB : MemLp (fun y => TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y -
            ci y * TangentialBesselOp.tanBesselL2 r δ m um y) 2
            (volume.restrict (C83.W9.HalfSpace n)) := by
          rw [hHalf]
          exact (memLp_tanBesselL2_halfSpace r m hrm hδ
            (memLp_smooth_mul hci_cd hci_cs hum_mem)).1.sub (memLp_smooth_mul hci_cd hci_cs hΛum)
        have hS1 : C83.W9.scalarTangentialNormSq ε (TangentialBesselOp.tanBesselL2 r δ m
              (C83.W9.tildeCoeff sys (fun z => (χi z : ℂ) • W_reg η z) a.1 a.2)) ≤
            2 * C83.W9.scalarTangentialNormSq ε
                (fun y => ci y * TangentialBesselOp.tanBesselL2 r δ m um y) +
              2 * C83.W9.scalarTangentialNormSq ε (fun y =>
                TangentialBesselOp.tanBesselL2 r δ m (fun z => ci z * um z) y -
                  ci y * TangentialBesselOp.tanBesselL2 r δ m um y) := by
          rw [hui]
          refine Eq.trans_le ?_ (scalarTangentialNormSq_add_le_two ε hA hB)
          congr 1
          funext y
          ring
        -- (S2) multiplier `χ̃i` on `(T W)~_a`
        have hS2 : C83.W9.scalarTangentialNormSq ε
              (fun y => ci y * TangentialBesselOp.tanBesselL2 r δ m um y) ≤
            ENNReal.ofReal ki ^ 2 * C83.W9.scalarTangentialNormSq ε Tw := by
          have e1 : C83.W9.scalarTangentialNormSq ε
              (fun y => ci y * TangentialBesselOp.tanBesselL2 r δ m um y) =
              C83.W9.scalarTangentialNormSq ε (fun y => ci y * Tw y) := by
            refine scalarTangentialNormSq_congr_nonpos fun y hy => ?_
            rw [hTw_tc y hy, ← mul_assoc, hcicm]
          rw [e1, hci]
          have h1 := hmul_i Tw hTw_mem
          have h2 := pow_le_pow_left₀ zero_le h1 2
          rw [C83.W9.sq_scalarTangentialNorm, mul_pow, C83.W9.sq_scalarTangentialNorm] at h2
          exact h2
        -- (S3) the tangential commutator (library request)
        have hS3 := hCK hδ um hum_mem
        rw [← hci] at hS3
        -- (S4) `‖Λ^{r-1+ε} ũm‖² ≲ ‖Λ^{r_prev+ε} ũo‖² + ‖ũo‖²`
        have hS4 : ∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖TangentialBesselOp.tanBesselL2 (r - 1 + ε) δ m um y‖ₑ ^ 2 ≤
            ENNReal.ofReal CL *
              (2 * (∫⁻ y in C83.W9.HalfSpaceOpen n,
                ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m uo y‖ₑ ^ 2) +
                (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖uo y‖ₑ ^ 2)) := by
          have h1 := hCL hδ uo huo_mem
          rw [← hcm, ← hum_eq] at h1
          refine h1.trans ?_
          gcongr
          exact (add_le_add (lintegral_tanBesselL2_mono m hs₁p hpm hδ huo_mem)
            (lintegral_tanBesselL2_mono m hs₂p hpm hδ huo_mem)).trans_eq (two_mul _).symm
        calc _ ≤ _ := hS1
          _ ≤ 2 * (ENNReal.ofReal ki ^ 2 * C83.W9.scalarTangentialNormSq ε Tw) +
              2 * (ENNReal.ofReal CK * (ENNReal.ofReal CL *
                (2 * (∫⁻ y in C83.W9.HalfSpaceOpen n,
                  ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m uo y‖ₑ ^ 2) +
                  (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖uo y‖ₑ ^ 2)) +
                (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖um y‖ₑ ^ 2))) := by
            gcongr
            refine hS3.trans ?_
            gcongr
          _ = _ := by ring
      -- assembly over the frame components
      have hEi := TanBesselSlice.tanRegEnergy_add_eq S sys r ε m hrm hrεm hδ χi (W_reg η)
        (fun I J => (hmemi I J).1)
      have hEo := TanBesselSlice.tanRegEnergy_add_eq S sys r_prev ε m hpm' hpm hδ χo (W_reg η)
        (fun I J => (hmemo I J).1)
      have hPeq : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
          C83.W9.scalarTangentialNormSq ε (TangentialBesselOp.tanBesselL2 r_prev δ m
            (C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • W_reg η z) I J)) =
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
            (C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • W_reg η z) I J) y‖ₑ ^ 2 := fun I J =>
        (TanBesselSlice.lintegral_tanBesselL2_add_eq r_prev ε m hpm' hpm hδ (hmemo I J).1).symm
      simp_rw [hPeq] at hEo
      rw [← Fintype.sum_prod_type'] at hEi hEo
      have hT : C83.W9.tangentialNormSq sys ε
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) =
          ∑ a : FormIdx n p q, C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys
            (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) a.1 a.2) := by
        unfold C83.W9.tangentialNormSq
        rw [← Fintype.sum_prod_type']
      have hTfin : C83.W9.tangentialNormSq sys ε
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) ≠ ⊤ := by
        rw [hT]
        exact ENNReal.sum_ne_top.mpr fun a _ => (hcomp a).1.ne
      have hPfin : ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
            (C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • W_reg η z) a.1 a.2) y‖ₑ ^ 2 ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun a _ => (tanBesselL2_halfSpace_facts hpm hδ (hmemo a.1 a.2).1).2.ne
      have hLofin := (lt_of_le_of_lt hLo ENNReal.ofReal_lt_top).ne
      have hLmfin := (lt_of_le_of_lt hLm ENNReal.ofReal_lt_top).ne
      set Tn := C83.W9.tangentialNormSq sys ε
          (TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η)) with hTn
      set Pn := ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m
            (C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • W_reg η z) a.1 a.2) y‖ₑ ^ 2 with hPn
      set Lon := ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖C83.W9.tildeCoeff sys (fun z => (χo z : ℂ) • W_reg η z) a.1 a.2 y‖ₑ ^ 2 with hLon
      set Lmn := ∑ a : FormIdx n p q, ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖C83.W9.tildeCoeff sys (fun z => (χm z : ℂ) • W_reg η z) a.1 a.2 y‖ₑ ^ 2 with hLmn
      have hX : ∑ a : FormIdx n p q, C83.W9.scalarTangentialNormSq ε
          (TangentialBesselOp.tanBesselL2 r δ m
            (C83.W9.tildeCoeff sys (fun z => (χi z : ℂ) • W_reg η z) a.1 a.2)) ≤
          2 * ENNReal.ofReal ki ^ 2 * Tn +
            2 * ENNReal.ofReal CK * (ENNReal.ofReal CL * (2 * Pn + Lon) + Lmn) := by
        refine (Finset.sum_le_sum fun a _ => (hcomp a).2).trans_eq ?_
        rw [hT, hPn, hLon, hLmn]
        first
          | (simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]; done)
          | (simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]; ring)
      have hRfin : 2 * ENNReal.ofReal ki ^ 2 * Tn +
          2 * ENNReal.ofReal CK * (ENNReal.ofReal CL * (2 * Pn + Lon) + Lmn) ≠ ⊤ := by
        have h2 : (2 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
        refine ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (ENNReal.mul_ne_top h2
          (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hTfin, ENNReal.mul_ne_top
          (ENNReal.mul_ne_top h2 ENNReal.ofReal_ne_top) (ENNReal.add_ne_top.mpr
            ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr
              ⟨ENNReal.mul_ne_top h2 hPfin, hLofin⟩), hLmfin⟩)⟩
      have hreal := ENNReal.toReal_mono hRfin hX
      rw [← hEi] at hreal
      have h2 : (2 : ENNReal) ≠ ⊤ := ENNReal.ofNat_ne_top
      have hPL : 2 * Pn + Lon ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top h2 hPfin, hLofin⟩
      have hPLm : ENNReal.ofReal CL * (2 * Pn + Lon) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPL
      have hK1 : 2 * ENNReal.ofReal ki ^ 2 * Tn ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) hTfin
      have hK2 : 2 * ENNReal.ofReal CK * (ENNReal.ofReal CL * (2 * Pn + Lon) + Lmn) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.mul_ne_top h2 ENNReal.ofReal_ne_top)
          (ENNReal.add_ne_top.mpr ⟨hPLm, hLmfin⟩)
      rw [ENNReal.toReal_add hK1 hK2] at hreal
      simp only [ENNReal.toReal_mul] at hreal
      rw [ENNReal.toReal_add hPLm hLmfin] at hreal
      simp only [ENNReal.toReal_mul] at hreal
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top h2 hPfin) hLofin] at hreal
      simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hki0,
        ENNReal.toReal_ofReal hCK0, ENNReal.toReal_ofReal hCL0, ← hEo] at hreal
      norm_num at hreal
      -- the pieces of `convRHS`
      have hLo' : Lon.toReal ≤ Ko * S.l2NormSq (W_reg η) :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKo0 (S.l2NormSq_nonneg _)) hLo
      have hLm' : Lmn.toReal ≤ Km * S.l2NormSq (W_reg η) :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hKm0 (S.l2NormSq_nonneg _)) hLm
      set Tw := TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η) with hTw
      have hQTw : 0 ≤ S.Q1Diag Tw := by
        have := S.l2NormSq_nonneg (S.weakDbar Tw)
        have := S.l2NormSq_nonneg (S.dbarStar Tw)
        have := S.l2NormSq_nonneg Tw
        simp only [C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag]
        linarith
      have hl2W : S.l2NormSq (W_reg η) ≤ S.Q1Diag (W_reg η) := by
        have h3 := S.l2NormSq_nonneg (S.weakDbar (W_reg η))
        have h4 := S.l2NormSq_nonneg (S.dbarStar (W_reg η))
        simp only [C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag]
        linarith
      have hl20 := S.l2NormSq_nonneg (W_reg η)
      have hGTw : 0 ≤ η * gradL2NormSq S Tw :=
        mul_nonneg hη.le (Finset.sum_nonneg fun k _ => S.l2NormSq_nonneg _)
      have hGW : 0 ≤ η * gradL2NormSq S (W_reg η) :=
        mul_nonneg hη.le (Finset.sum_nonneg fun k _ => S.l2NormSq_nonneg _)
      have hD1 : 0 ≤ tanRegDbarEnergy S sys r_prev δ m χo (W_reg η) := ENNReal.toReal_nonneg
      have hD2 : 0 ≤ tanRegDbarStarEnergy S sys r_prev δ m χo (W_reg η) := ENNReal.toReal_nonneg
      have hD3 : 0 ≤ η * tanRegGradEnergy S sys r_prev δ m χo (W_reg η) :=
        mul_nonneg hη.le (Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg)
      have hEo0 : 0 ≤ tanRegEnergy S sys (r_prev + ε) δ m χo (W_reg η) := ENNReal.toReal_nonneg
      have hT0 : 0 ≤ Tn.toReal := ENNReal.toReal_nonneg
      set cv := convRHS S sys (W_reg η) ε r_prev r δ η m χm χo with hcv
      have hcvT : Tn.toReal ≤ cv := by rw [hcv]; unfold convRHS; linarith
      have hcvE : tanRegEnergy S sys (r_prev + ε) δ m χo (W_reg η) ≤ cv := by
        rw [hcv]; unfold convRHS; linarith
      have hcvL : S.l2NormSq (W_reg η) ≤ cv := by rw [hcv]; unfold convRHS; linarith
      have f1 := mul_le_mul_of_nonneg_left hcvT (by positivity : (0 : ℝ) ≤ 2 * ki ^ 2)
      have f2 := mul_le_mul_of_nonneg_left hcvE (by positivity : (0 : ℝ) ≤ 2 * CK * (2 * CL))
      have f3 := mul_le_mul_of_nonneg_left hcvL
        (by positivity : (0 : ℝ) ≤ 2 * CK * (CL * Ko + Km))
      have g1 := mul_le_mul_of_nonneg_left hLo' (by positivity : (0 : ℝ) ≤ 2 * CK * CL)
      have g2 := mul_le_mul_of_nonneg_left hLm' (by positivity : (0 : ℝ) ≤ 2 * CK)
      linarith
    -- (C2) `∂̄` at level `r` on `χi`: `T ∂̄ W = ∂̄ T W - [∂̄, T] W`; `[∂̄, T]` has tangential
    -- derivatives (order `r ≤ r_prev + ε`), cutoff derivatives, and the normal derivative
    -- `∂_ν W` at tangential order `r - 1 ≤ r_prev`, recovered (non-characteristic boundary) from
    -- `∂̄ W`, `ϑ W` at level `r_prev` and tangential derivatives.
    have hC2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
        tanRegDbarEnergy S sys r δ m χi (W_reg η) ≤
          C * convRHS S sys (W_reg η) ε r_prev r δ η m χm χo := by
      obtain ⟨-, -, -, -, -, -, hU_sub', -⟩ := id hsub
      obtain ⟨C, hC0, hC⟩ := tanRegDbarEnergy_le_conv S sys hsub.2.2.2.2.2.1 hU_sub' hsub.1 hsub.2.1
        hsub.2.2.1 hsub.2.2.2.1 hε1 hχi_cd hχi_cs (hχi_sub.trans hVU) hχm_cd hχm_cs
        (hχm_ts.trans (Set.inter_subset_right.trans hVU)) hχo_cd hχo_cs (hχo_sub.trans hVU)
        ⟨Om, hOm, hiOm, hOm1⟩ hχo_eq hrp0 hr_lo hr_hi m hm
      refine ⟨C, hC0, fun {η δ} hη hη1 hδ => ?_⟩
      unfold convRHS
      exact hC (hreg_cl hη hη1) hδ hη hη1
    -- (C3) `∂̄*` at level `r` on `χi`: as (C2) with `[ϑ, T]`; `T` preserves the boundary
    -- condition, so `∂̄* (T W) = ϑ (T W)`.
    have hC3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
        tanRegDbarStarEnergy S sys r δ m χi (W_reg η) ≤
          C * convRHS S sys (W_reg η) ε r_prev r δ η m χm χo := by
      obtain ⟨-, -, -, -, -, -, hU_sub', -⟩ := id hsub
      obtain ⟨C, hC0, hC⟩ := tanRegDbarStarEnergy_le_conv S sys hsub.2.2.2.2.2.1 hU_sub' hsub.1 hsub.2.1
        hsub.2.2.1 hsub.2.2.2.1 hε1 hχi_cd hχi_cs (hχi_sub.trans hVU) hχm_cd hχm_cs
        (hχm_ts.trans (Set.inter_subset_right.trans hVU)) hχo_cd hχo_cs (hχo_sub.trans hVU)
        ⟨Om, hOm, hiOm, hOm1⟩ hχo_eq hrp0 hr_lo hr_hi m hm
      refine ⟨C, hC0, fun {η δ} hη hη1 hδ => ?_⟩
      unfold convRHS
      exact hC (hreg_cl hη hη1) hδ hη hη1
    -- (C4) `η`-weighted gradient at level `r` on `χi`: `[∂_k, T]` (order `r`, cutoff
    -- derivatives), weighted by `η ≤ 1`.
    have hC4 : ∃ C : ℝ, 0 ≤ C ∧ ∀ {η δ : ℝ}, 0 < η → η ≤ 1 → 0 < δ →
        η * tanRegGradEnergy S sys r δ m χi (W_reg η) ≤
          C * convRHS S sys (W_reg η) ε r_prev r δ η m χm χo := by
      obtain ⟨-, -, -, -, -, -, hU_sub', -⟩ := id hsub
      obtain ⟨C, hC0, hC⟩ := tanRegGradEnergy_le_conv S sys hsub.2.2.2.2.2.1 hU_sub' hsub.1 hsub.2.1
        hsub.2.2.1 hsub.2.2.2.1 hε1 hχi_cd hχi_cs (hχi_sub.trans hVU) hχm_cd hχm_cs
        (hχm_ts.trans (Set.inter_subset_right.trans hVU)) hχo_cd hχo_cs (hχo_sub.trans hVU)
        ⟨Om, hOm, hiOm, hOm1⟩ hχo_eq hrp0 hr_lo hr_hi m hm
      refine ⟨C, hC0, fun {η δ} hη hη1 hδ => ?_⟩
      unfold convRHS
      exact hC (hreg_cl hη hη1) hδ hη hη1
    -- assembly: `convRHS ≤ B + Csub B + M + ‖α‖²`
    obtain ⟨C1, hC1_0, hC1⟩ := hC1
    obtain ⟨C2, hC2_0, hC2⟩ := hC2
    obtain ⟨C3, hC3_0, hC3⟩ := hC3
    obtain ⟨C4, hC4_0, hC4⟩ := hC4
    set R : ℝ := B + Csub * B + (M + S.l2NormSq α) with hR
    refine ⟨(C1 + C2 + C3 + C4) * R, fun {η δ} hη hη1 hδ => ?_⟩
    have hXR : convRHS S sys (W_reg η) ε r_prev r δ η m χm χo ≤ R := by
      obtain ⟨h1, -⟩ := hcb hη hη1 hδ
      set Tw := TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η) with hTw
      have hX0 : 0 ≤ S.Q1Diag Tw := by
        have := S.l2NormSq_nonneg (S.weakDbar Tw)
        have := S.l2NormSq_nonneg (S.dbarStar Tw)
        have := S.l2NormSq_nonneg Tw
        simp only [C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag]
        linarith
      have hG0 : 0 ≤ η * gradL2NormSq S Tw :=
        mul_nonneg hη.le (Finset.sum_nonneg fun k _ => S.l2NormSq_nonneg _)
      have hBη := hB hη hη1 hδ
      have hτ : (C83.W9.tangentialNormSq sys ε Tw).toReal ≤ Csub * S.Q1Diag Tw :=
        ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCsub.le hX0) h1
      have hτB : Csub * S.Q1Diag Tw ≤ Csub * B :=
        mul_le_mul_of_nonneg_left (by linarith) hCsub.le
      have hMη := hM hη hη1 hδ
      have hEη := (hreg hη hη1).2.2
      unfold convRHS
      linarith
    have e1 := hC1 hη hη1 hδ
    have e2 := hC2 hη hη1 hδ
    have e3 := hC3 hη hη1 hδ
    have e4 := hC4 hη hη1 hδ
    have f1 := mul_le_mul_of_nonneg_left hXR hC1_0
    have f2 := mul_le_mul_of_nonneg_left hXR hC2_0
    have f3 := mul_le_mul_of_nonneg_left hXR hC3_0
    have f4 := mul_le_mul_of_nonneg_left hXR hC4_0
    have : (C1 + C2 + C3 + C4) * R = C1 * R + C2 * R + C3 * R + C4 * R := by ring
    linarith
  -- Step 2 (absorption): `X + η G ≤ a √X + b` with `X = Q₁(T W_η)` gives `X + η G ≤ a² + 2 b`.
  obtain ⟨Cα, hCα, hpair⟩ := hpair
  set a : ℝ := 2 * Cα * Real.sqrt (Csub + 1) with ha_def
  set b : ℝ := Ccomm * (M + S.l2NormSq α) with hb_def
  refine hconvert (a ^ 2 + 2 * b) fun {η δ} hη hη1 hδ => ?_
  obtain ⟨h1, h2⟩ := hcb hη hη1 hδ
  set Tw := TangentialBesselOp.locFormTanBessel S sys r δ m χm (W_reg η) with hTw
  set Ta := TangentialBesselOp.locFormTanBessel S sys r δ m χm α with hTa
  set X : ℝ := S.Q1Diag Tw with hX
  set G : ℝ := η * gradL2NormSq S Tw with hG
  have hl2 : 0 ≤ S.l2NormSq Tw := S.l2NormSq_nonneg _
  have hX_ge : S.l2NormSq Tw ≤ X := by
    have h3 := S.l2NormSq_nonneg (S.weakDbar Tw)
    have h4 := S.l2NormSq_nonneg (S.dbarStar Tw)
    simp only [hX, C83.W9.Setting.Q1Diag, C83.W9.Setting.QDiag]
    linarith
  have hX0 : 0 ≤ X := hl2.trans hX_ge
  have hG0 : 0 ≤ G := by
    refine mul_nonneg hη.le ?_
    exact Finset.sum_nonneg fun k _ => S.l2NormSq_nonneg _
  have htop : C83.W9.tangentialNormSq sys ε Tw < ⊤ := lt_of_le_of_lt h1 ENNReal.ofReal_lt_top
  have hτ : (C83.W9.tangentialNormSq sys ε Tw).toReal ≤ Csub * X :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hCsub.le hX0) h1
  have hpe := hpair hη hη1 hδ htop
  have hsq : Real.sqrt ((C83.W9.tangentialNormSq sys ε Tw).toReal + S.l2NormSq Tw) ≤
      Real.sqrt (Csub + 1) * Real.sqrt X := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hre : 2 * (S.l2Inner Ta Tw).re ≤ a * Real.sqrt X := by
    have := le_abs_self (S.l2Inner Ta Tw).re
    have hCα' := mul_le_mul_of_nonneg_left hsq hCα
    rw [ha_def]
    nlinarith
  have hE : RegularizeElliptic.tanRegEnergy S sys (r_prev + ε) δ m χo (W_reg η) +
      tanRegDbarEnergy S sys r_prev δ m χo (W_reg η) +
      tanRegDbarStarEnergy S sys r_prev δ m χo (W_reg η) +
      η * tanRegGradEnergy S sys r_prev δ m χo (W_reg η) +
      S.Q1Diag (W_reg η) + η * gradL2NormSq S (W_reg η) ≤ M + S.l2NormSq α := by
    have := hM hη hη1 hδ
    have := (hreg hη hη1).2.2
    linarith
  have hb : Ccomm * (RegularizeElliptic.tanRegEnergy S sys (r_prev + ε) δ m χo (W_reg η) +
      tanRegDbarEnergy S sys r_prev δ m χo (W_reg η) +
      tanRegDbarStarEnergy S sys r_prev δ m χo (W_reg η) +
      η * tanRegGradEnergy S sys r_prev δ m χo (W_reg η) +
      S.Q1Diag (W_reg η) + η * gradL2NormSq S (W_reg η)) ≤ b :=
    mul_le_mul_of_nonneg_left hE hCcomm.le
  have hmain : X + G ≤ a * Real.sqrt X + b := by
    have := h2
    linarith
  have hsqX : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0
  have hamgm : a * Real.sqrt X ≤ a ^ 2 / 2 + X / 2 := by
    nlinarith [sq_nonneg (Real.sqrt X - a)]
  linarith

/-- Passage to the limit `η → 0+` (strong convergence `W_η → W` in `DomQ`) and then `δ → 0+`
(monotone convergence of the regularized tangential Bessel energies). -/
private lemma stage_final {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε Csub : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε Csub)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    {W_reg : ℝ → PQForm n p q} (hreg : RegProps S α W_reg)
    (hconv : Filter.Tendsto (fun η => S.Q1Diag (W_reg η - W))
      (nhdsWithin 0 (Set.Ioc 0 1)) (nhds 0))
    {ϑ : Cn n → ℝ} (hϑ_cd : ContDiff ℝ ∞ ϑ) (hϑ_cs : HasCompactSupport ϑ)
    (hϑ_sub : tsupport ϑ ⊆ U) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) (hm : t + ε + 2 ≤ (2 * m : ℝ))
    (hP : StageBound S sys W_reg ε t m ϑ) :
    (∀ I J, C83.W9.scalarTangentialNormSq (t + ε)
      (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • W z) I J) < ⊤) ∧
    (∀ I J, C83.W9.scalarTangentialNormSq t
      (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • S.weakDbar W z) I J) < ⊤) ∧
    (∀ I J, C83.W9.scalarTangentialNormSq t
      (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • S.dbarStar W z) I J) < ⊤) := by
  classical
  have hq1 : 1 ≤ q := hsub.2.1
  obtain ⟨M, hM⟩ := hP
  -- (f1) `η → 0+` at fixed `δ > 0`: `W_η → W`, `∂̄ W_η → ∂̄ W`, `∂̄* W_η → ∂̄* W` in `L²`
  -- (from `Q₁(W_η - W) → 0` and `L²`-linearity of `∂̄`, `∂̄*` on `DomQ`), and for fixed `δ` the
  -- regularized energies are `L²`-continuous (`tanBesselReg_bounds`, part 1); the gradient
  -- term `η * tanRegGradEnergy ≥ 0` is dropped.
  have hlim : ∀ {δ : ℝ}, 0 < δ →
      tanRegEnergy S sys (t + ε) δ m ϑ W + tanRegDbarEnergy S sys t δ m ϑ W +
        tanRegDbarStarEnergy S sys t δ m ϑ W ≤ M := by
    intro δ hδ
    have hε0' : 0 < ε := hsub.2.2.2.1
    obtain ⟨-, -, -, -, -, -, hU_sub, -⟩ := id hsub
    obtain ⟨K1, hK1_0, hK1⟩ := tildeCoeff_cutoff_bound (p := p) S sys hϑ_cd hϑ_cs
      (hϑ_sub.trans hU_sub)
    have hdsL2' : ∀ {u : PQForm n p q}, u ∈ C83.W9.DomQ S p q →
        C83.W9.MemL2Form S (S.dbarStar u) := fun {u} hu => by
      have hs := (C83.W9.Setting.dbarStar_spec hu.2).2.2
      rw [if_pos hq1] at hs
      exact hs.1
    have hWL2 : C83.W9.MemL2Form S W := (C83.W9.Setting.weakDbar_spec hW.1).1
    have hdbL2 : C83.W9.MemL2Form S (S.weakDbar W) := (C83.W9.Setting.weakDbar_spec hW.1).2.1
    obtain ⟨C1, hC1⟩ := tanRegEnergy_le_of_near S sys hK1_0 (fun w hw => hK1 w hw)
      (τ := t + ε) (m := m) (by linarith) hδ hWL2
    obtain ⟨C2, hC2⟩ := tanRegEnergy_le_of_near S sys hK1_0 (fun w hw => hK1 w hw)
      (τ := t) (m := m) (by linarith) hδ hdbL2
    obtain ⟨C3, hC3⟩ := tanRegEnergy_le_of_near S sys hK1_0 (fun w hw => hK1 w hw)
      (τ := t) (m := m) (by linarith) hδ (hdsL2' hW)
    set E : ℝ := tanRegEnergy S sys (t + ε) δ m ϑ W + tanRegDbarEnergy S sys t δ m ϑ W +
      tanRegDbarStarEnergy S sys t δ m ϑ W with hE_def
    set C : ℝ := C1 + C2 + C3 with hC_def
    have key : ∀ {η : ℝ}, 0 < η → η ≤ 1 → ∀ {κ : ℝ}, 0 < κ →
        E ≤ M + 2 * κ * (3 * K1) * S.Q1Diag (W_reg η - W) + (2 * κ)⁻¹ * |C| := by
      intro η hη hη1 κ hκ
      have hdom := (hreg hη hη1).1
      have hηL2 : C83.W9.MemL2Form S (W_reg η) := (C83.W9.Setting.weakDbar_spec hdom.1).1
      have hηdb : C83.W9.MemL2Form S (S.weakDbar (W_reg η)) :=
        (C83.W9.Setting.weakDbar_spec hdom.1).2.1
      have e1 := hC1 hηL2 hκ
      have e2 := hC2 hηdb hκ
      have e3 := hC3 (hdsL2' hdom) hκ
      have hQ : S.Q1Diag (W_reg η - W) = S.l2NormSq (S.weakDbar (W_reg η - W)) +
          S.l2NormSq (S.dbarStar (W_reg η - W)) + S.l2NormSq (W_reg η - W) := rfl
      have n1 := S.l2NormSq_nonneg (S.weakDbar (W_reg η - W))
      have n2 := S.l2NormSq_nonneg (S.dbarStar (W_reg η - W))
      have n3 := S.l2NormSq_nonneg (W_reg η - W)
      have hd2 := l2NormSq_weakDbar_sub hdom hW
      have hd3 := l2NormSq_dbarStar_sub hq1 hdom hW
      have hMη := hM hη hη1 hδ
      have hgrad : 0 ≤ η * tanRegGradEnergy S sys t δ m ϑ (W_reg η) :=
        mul_nonneg hη.le (Finset.sum_nonneg fun k _ => ENNReal.toReal_nonneg)
      have hκ0 : 0 ≤ 2 * κ := by positivity
      have hsum : S.l2NormSq (W_reg η - W) +
          S.l2NormSq (S.weakDbar (W_reg η) - S.weakDbar W) +
          S.l2NormSq (S.dbarStar (W_reg η) - S.dbarStar W) ≤ 3 * S.Q1Diag (W_reg η - W) := by
        rw [hd2, hd3]; linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hκ0 hK1_0)
      have hCabs : (2 * κ)⁻¹ * C ≤ (2 * κ)⁻¹ * |C| :=
        mul_le_mul_of_nonneg_left (le_abs_self C) (inv_nonneg.mpr hκ0)
      unfold tanRegDbarEnergy tanRegDbarStarEnergy at hMη hE_def
      have hring : 2 * κ * (K1 * S.l2NormSq (W_reg η - W)) +
          2 * κ * (K1 * S.l2NormSq (S.weakDbar (W_reg η) - S.weakDbar W)) +
          2 * κ * (K1 * S.l2NormSq (S.dbarStar (W_reg η) - S.dbarStar W)) =
          2 * κ * K1 * (S.l2NormSq (W_reg η - W) +
            S.l2NormSq (S.weakDbar (W_reg η) - S.weakDbar W) +
            S.l2NormSq (S.dbarStar (W_reg η) - S.dbarStar W)) := by ring
      have hring2 : (2 * κ)⁻¹ * C = (2 * κ)⁻¹ * C1 + (2 * κ)⁻¹ * C2 + (2 * κ)⁻¹ * C3 := by
        rw [hC_def]; ring
      have hring3 : 2 * κ * K1 * (3 * S.Q1Diag (W_reg η - W)) =
          2 * κ * (3 * K1) * S.Q1Diag (W_reg η - W) := by ring
      rw [hE_def]
      linarith
    haveI : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
    refine le_of_forall_pos_lt_add fun ε' hε' => ?_
    set κ : ℝ := (|C| + 1) / ε' with hκ_def
    have hκ : 0 < κ := by positivity
    set A : ℝ := 2 * κ * (3 * K1) with hA_def
    have hA0 : 0 ≤ A := by positivity
    set r : ℝ := ε' / (2 * (A + 1)) with hr_def
    have hr : 0 < r := by positivity
    obtain ⟨η, hQη, hηmem⟩ := ((hconv.eventually_lt_const hr).and self_mem_nhdsWithin).exists
    have hk := key hηmem.1 hηmem.2 hκ
    have hQr : S.Q1Diag (W_reg η - W) < r := hQη
    have hAr : A * S.Q1Diag (W_reg η - W) ≤ A * r := mul_le_mul_of_nonneg_left hQr.le hA0
    have hAr2 : A * r < ε' / 2 := by
      rw [show A * r = ε' / 2 * (A / (A + 1)) by rw [hr_def]; field_simp]
      exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one (by positivity)).mpr (by linarith))
    have hC2' : (2 * κ)⁻¹ * |C| < ε' / 2 := by
      rw [show (2 * κ)⁻¹ * |C| = ε' / 2 * (|C| / (|C| + 1)) by rw [hκ_def]; field_simp]
      exact mul_lt_of_lt_one_right (by positivity)
        ((div_lt_one (by positivity)).mpr (by linarith))
    linarith
  -- (f2) `δ → 0+`: a `δ`-uniform bound on the (finite, fixed-`δ`) regularized energy of an `L²`
  -- form gives finiteness of the tangential norms (`tanBesselReg_bounds`, parts 1 and 2).
  have hsup : ∀ {q' : ℕ} (u : PQForm n p q') {τ : ℝ}, 0 ≤ τ → τ + 2 ≤ (2 * m : ℝ) →
      C83.W9.MemL2Form S u → ∀ B : ℝ, (∀ {δ : ℝ}, 0 < δ → tanRegEnergy S sys τ δ m ϑ u ≤ B) →
      ∀ I J, C83.W9.scalarTangentialNormSq τ
        (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • u z) I J) < ⊤ := by
    intro q' u τ _ hτm hu B hB I J
    obtain ⟨-, -, -, -, -, hU, hU_sub, -⟩ := id hsub
    exact tangential_finite_of_uniform S sys hU hU_sub hϑ_cd hϑ_cs hϑ_sub m u hτm hu B hB I J
  have hε0 : 0 < ε := hsub.2.2.2.1
  have hWL2 : C83.W9.MemL2Form S W := (C83.W9.Setting.weakDbar_spec hW.1).1
  have hdbL2 : C83.W9.MemL2Form S (S.weakDbar W) := (C83.W9.Setting.weakDbar_spec hW.1).2.1
  have hdsL2 : C83.W9.MemL2Form S (S.dbarStar W) := by
    have hs := (C83.W9.Setting.dbarStar_spec hW.2).2.2
    rw [if_pos hq1] at hs
    exact hs.1
  have hn1 : ∀ {δ : ℝ}, 0 ≤ tanRegEnergy S sys (t + ε) δ m ϑ W := ENNReal.toReal_nonneg
  have hn2 : ∀ {δ : ℝ}, 0 ≤ tanRegDbarEnergy S sys t δ m ϑ W := ENNReal.toReal_nonneg
  have hn3 : ∀ {δ : ℝ}, 0 ≤ tanRegDbarStarEnergy S sys t δ m ϑ W := ENNReal.toReal_nonneg
  refine ⟨hsup W (by linarith) (by linarith) hWL2 M fun {δ} hδ => ?_,
    hsup (S.weakDbar W) ht (by linarith) hdbL2 M fun {δ} hδ => ?_,
    hsup (S.dbarStar W) ht (by linarith) hdsL2 M fun {δ} hδ => ?_⟩
  · have := hlim hδ; have := @hn2 δ; have := @hn3 δ; linarith
  · have := hlim hδ; have := @hn1 δ; have := @hn3 δ
    change tanRegDbarEnergy S sys t δ m ϑ W ≤ M
    linarith
  · have := hlim hδ; have := @hn1 δ; have := @hn2 δ
    change tanRegDbarStarEnergy S sys t δ m ϑ W ≤ M
    linarith

/-- Energy bound for the elliptic-regularized solution tested against itself. -/
private lemma reg_energy_le' {n p q : ℕ} {S : C83.W9.Setting n} {α a : PQForm n p q} {η : ℝ}
    (hα : C83.W9.MemL2Form S α) (ha : a ∈ C83.W9.DomQ S p q) (hη : 0 ≤ η)
    (hid : S.Q1 a a + (η : ℂ) * gradL2Inner S a a = S.l2Inner α a) :
    S.Q1Diag a + η * gradL2NormSq S a ≤ S.l2NormSq α := by
  have hre := congrArg Complex.re hid
  rw [Complex.add_re, Complex.re_ofReal_mul, Q1_self_re ha, gradL2Inner_self_re] at hre
  have ha_l2 : C83.W9.MemL2Form S a := (memL2Form_weakDbar_of_domQ ha).1
  have hcs := l2Inner_cauchySchwarz_re hα ha_l2
  have hX_ge : S.l2NormSq a ≤ S.Q1Diag a + η * gradL2NormSq S a := by
    have h1 := l2NormSq_le_Q1Diag S a
    have h2 := gradL2NormSq_nonneg S a
    nlinarith
  set X := S.Q1Diag a + η * gradL2NormSq S a with hX
  have hA0 : 0 ≤ S.l2Norm α := Real.sqrt_nonneg _
  have hA2 : S.l2Norm α ^ 2 = S.l2NormSq α := Real.sq_sqrt (S.l2NormSq_nonneg α)
  have ha_le : S.l2Norm a ≤ Real.sqrt X := Real.sqrt_le_sqrt hX_ge
  have hX0 : 0 ≤ X := le_trans (S.l2NormSq_nonneg a) hX_ge
  have hs2 : Real.sqrt X ^ 2 = X := Real.sq_sqrt hX0
  have hs0 : 0 ≤ Real.sqrt X := Real.sqrt_nonneg X
  have hXle : X ≤ S.l2Norm α * Real.sqrt X := by
    calc X = (S.l2Inner α a).re := hre
      _ ≤ |(S.l2Inner α a).re| := le_abs_self _
      _ ≤ S.l2Norm α * S.l2Norm a := hcs
      _ ≤ S.l2Norm α * Real.sqrt X := mul_le_mul_of_nonneg_left ha_le hA0
  rcases le_or_gt (Real.sqrt X) (S.l2Norm α) with h | h
  · have := mul_le_mul h h hs0 hA0
    nlinarith
  · nlinarith

/-- Céa-type bound `Q₁(a - W) ≤ η ‖∇φ‖² / 2 + Q₁(φ - W)` for elliptic regularization. -/
private lemma reg_Q1Diag_sub_le' {n p q : ℕ} {S : C83.W9.Setting n} (hq : 1 ≤ q)
    {a W φ : PQForm n p q} {η : ℝ} (hη : 0 ≤ η)
    (ha : a ∈ C83.W9.DomQ S p q) (hW : W ∈ C83.W9.DomQ S p q) (hφ : φ ∈ C83.W9.DomQ S p q)
    (hida : S.Q1 a a + (η : ℂ) * gradL2Inner S a a = S.Q1 W a)
    (hidφ : S.Q1 a φ + (η : ℂ) * gradL2Inner S a φ = S.Q1 W φ) :
    S.Q1Diag (a - W) ≤ η * gradL2NormSq S φ / 2 + S.Q1Diag (φ - W) := by
  have he : a - W ∈ C83.W9.DomQ S p q := mem_domQ_sub hq ha hW
  have hφW : φ - W ∈ C83.W9.DomQ S p q := mem_domQ_sub hq hφ hW
  have h1 : S.Q1 (a - W) a = -((η : ℂ) * gradL2Inner S a a) := by
    rw [Q1_sub_left hq ha hW ha, ← hida]; ring
  have h2 : S.Q1 (a - W) φ = -((η : ℂ) * gradL2Inner S a φ) := by
    rw [Q1_sub_left hq ha hW hφ, ← hidφ]; ring
  have h3 : S.Q1 (a - W) (a - W) =
      S.Q1 (a - W) a - S.Q1 (a - W) φ + S.Q1 (a - W) (φ - W) := by
    rw [Q1_sub_right hq he ha hW, Q1_sub_right hq he hφ hW]; ring
  have hdiag : S.Q1Diag (a - W) = -(η * gradL2NormSq S a) + η * (gradL2Inner S a φ).re +
      (S.Q1 (a - W) (φ - W)).re := by
    rw [← Q1_self_re he, h3, h1, h2]
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.re_ofReal_mul,
      gradL2Inner_self_re]
    ring
  have hg := gradL2Inner_re_le S a φ
  have hcs := Q1_cauchySchwarz_re he hφW
  have hE0 := Q1Diag_nonneg S (a - W)
  have hF0 := Q1Diag_nonneg S (φ - W)
  have hsE := Real.sq_sqrt hE0
  have hsF := Real.sq_sqrt hF0
  have hab : (S.Q1 (a - W) (φ - W)).re ≤ S.Q1Diag (a - W) / 2 + S.Q1Diag (φ - W) / 2 := by
    nlinarith [le_abs_self (S.Q1 (a - W) (φ - W)).re,
      sq_nonneg (Real.sqrt (S.Q1Diag (a - W)) - Real.sqrt (S.Q1Diag (φ - W)))]
  have hηg : η * (gradL2Inner S a φ).re ≤
      η * gradL2NormSq S a + η * gradL2NormSq S φ / 4 := by
    have h := mul_le_mul_of_nonneg_left hg hη
    have h' : η * (gradL2NormSq S a + gradL2NormSq S φ / 4) =
        η * gradL2NormSq S a + η * gradL2NormSq S φ / 4 := by ring
    linarith
  linarith

/-- Strong convergence `Q₁(W_η - W) → 0` for the elliptic-regularized solutions. -/
private lemma tendsto_reg_Q1Diag_sub' {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {α W : PQForm n p q} (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    (W_reg : ℝ → PQForm n p q)
    (hsol : ∀ {η : ℝ}, 0 < η → η ≤ 1 →
      InSmoothH1Closure S p q (W_reg η) ∧
      ∀ φ, InSmoothH1Closure S p q φ →
        S.Q1 (W_reg η) φ + (η : ℂ) * gradL2Inner S (W_reg η) φ = S.l2Inner α φ) :
    Filter.Tendsto (fun η => S.Q1Diag (W_reg η - W)) (nhdsWithin 0 (Set.Ioc 0 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨φ, hφ, hφW⟩ := smoothDomQ_dense_in_domQ S hp hq1 hqn hW (half_pos hε)
  have hφd : φ ∈ C83.W9.DomQ S p q := smoothDomQ_subset_domQ hp hqn hφ
  have hg0 : 0 ≤ gradL2NormSq S φ := gradL2NormSq_nonneg S φ
  refine ⟨ε / (gradL2NormSq S φ + 1), div_pos hε (by linarith), fun {η} hη hdist => ?_⟩
  obtain ⟨hη0, hη1⟩ := hη
  rw [Real.dist_eq, sub_zero] at hdist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Q1Diag_nonneg S _)]
  obtain ⟨hcl, hid⟩ := hsol hη0 hη1
  have ha := hcl.1
  have hida : S.Q1 (W_reg η) (W_reg η) + (η : ℂ) * gradL2Inner S (W_reg η) (W_reg η) =
      S.Q1 W (W_reg η) := by
    rw [hid _ hcl, hQ1 _ ha]
  have hidφ : S.Q1 (W_reg η) φ + (η : ℂ) * gradL2Inner S (W_reg η) φ = S.Q1 W φ := by
    rw [hid _ (inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn hφ), hQ1 _ hφd]
  have key := reg_Q1Diag_sub_le' hq1 hη0.le ha hW hφd hida hidφ
  have hη_lt : η < ε / (gradL2NormSq S φ + 1) := by rwa [abs_of_pos hη0] at hdist
  have hηg : η * gradL2NormSq S φ < ε := by
    have h1 : η * (gradL2NormSq S φ + 1) < ε := by
      rwa [lt_div_iff₀ (by linarith)] at hη_lt
    nlinarith
  linarith

/-- Tangential regularity of `ϑ • W` of order `s + 2ε` and of `ϑ • ∂̄W`, `ϑ • ϑ_g W` of order
`s + ε`, for any real cutoff `ϑ` supported in an open `V ⊆ U` on which `α ∈ H^s` locally. -/
private lemma tangential_bootstrap {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C) (hε1 : ε ≤ 1)
    {α W : PQForm n p q} (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {V : Set (Cn n)} (hV : IsOpen V) (hVU : V ⊆ U) {s : ℝ} (hs : 0 ≤ s)
    (hα_loc : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => ψ z • α z))
    {ϑ : Cn n → ℝ} (hϑ_cd : ContDiff ℝ ∞ ϑ) (hϑ_cs : HasCompactSupport ϑ)
    (hϑ_sub : tsupport ϑ ⊆ V) :
    (∀ I J, C83.W9.scalarTangentialNormSq (s + 2 * ε)
      (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • W z) I J) < ⊤) ∧
    (∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • S.weakDbar W z) I J) < ⊤) ∧
    (∀ I J, C83.W9.scalarTangentialNormSq (s + ε)
      (C83.W9.tildeCoeff sys (fun z => (ϑ z : ℂ) • S.dbarStar W z) I J) < ⊤) := by
  classical
  have hp : p ≤ n := hsub.1
  have hq1 : 1 ≤ q := hsub.2.1
  have hqn : q ≤ n := hsub.2.2.1
  obtain ⟨W_reg, hsol⟩ := exists_elliptic_reg_solution S hp hq1 hqn hα
  have hreg_cl : ∀ {η : ℝ}, 0 < η → η ≤ 1 → InSmoothH1Closure S p q (W_reg η) :=
    fun hη0 hη1 => (hsol hη0 hη1).1
  have hreg : RegProps S α W_reg := fun {η} hη0 hη1 => by
    obtain ⟨hcl, hid⟩ := hsol hη0 hη1
    exact ⟨hcl.1, memHsOn_one_of_inSmoothH1Closure S hcl, reg_energy_le' hα hcl.1 hη0.le (hid _ hcl)⟩
  have hconv : Filter.Tendsto (fun η => S.Q1Diag (W_reg η - W))
      (nhdsWithin 0 (Set.Ioc 0 1)) (nhds 0) :=
    tendsto_reg_Q1Diag_sub' S hp hq1 hqn hW hQ1 W_reg hsol
  have hcomm : CommProps S sys U ε C α W_reg := by
    intro χ χ₁ hχ hχc hχU hχ₁ hχ₁c hχ₁U hχχ₁ r_prev r m h0 h1 h2 h3
    obtain ⟨C_comm, hC, hCb⟩ := elliptic_reg_q1_commutator S sys hsub hε1 hα W_reg hsol
      χ χ₁ hχ hχc hχU hχ₁ hχ₁c hχ₁U hχχ₁ m h0 h1 h2 h3
    refine ⟨C_comm, hC, fun {η δ} hη0 hη1 hδ => ?_⟩
    exact ⟨elliptic_reg_subelliptic S sys hsub hε1 hα W_reg hsol
      χ χ₁ hχ hχc hχU hχ₁ hχ₁c hχ₁U hχχ₁ m h0 h1 h2 h3 hη0 hη1 hδ, hCb hη0 hη1 hδ⟩
  have hε0 : 0 < ε := hsub.2.2.2.1
  -- number of half-steps and step length
  obtain ⟨N, d, hN, hd0, hdε, hNd⟩ : ∃ (N : ℕ) (d : ℝ), 0 < N ∧ 0 ≤ d ∧ d ≤ ε / 2 ∧
      (N : ℝ) * d = s + ε := by
    refine ⟨⌈2 * (s + ε) / ε⌉₊, (s + ε) / ⌈2 * (s + ε) / ε⌉₊,
      Nat.ceil_pos.mpr (by positivity), by positivity, ?_, ?_⟩
    · have h1 : 2 * (s + ε) / ε ≤ (⌈2 * (s + ε) / ε⌉₊ : ℝ) := Nat.le_ceil _
      have hpos : (0 : ℝ) < (⌈2 * (s + ε) / ε⌉₊ : ℝ) :=
        Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))
      rw [div_le_iff₀ hε0] at h1
      rw [div_le_iff₀ hpos]
      linarith
    · have hpos : (⌈2 * (s + ε) / ε⌉₊ : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr (Nat.ceil_pos.mpr (by positivity))).ne'
      field_simp
  -- Bessel regularization exponent
  obtain ⟨m, hm⟩ : ∃ m : ℕ, s + 2 * ε + 2 ≤ (2 * m : ℝ) := by
    refine ⟨⌈s + 2 * ε⌉₊ + 2, ?_⟩
    have := Nat.le_ceil (s + 2 * ε)
    push_cast
    linarith
  -- nested cutoffs `c 0 ⊇ c 1 ⊇ ⋯ ⊇ c N = ϑ`
  obtain ⟨θ, hθ, hθ_nest, O_last, hO_last, hK_last, hO_last1⟩ :=
    exists_nested_cutoffs hϑ_cs.isCompact hV hϑ_sub (N - 1)
  obtain ⟨c, hc, hc_nest, hcN⟩ : ∃ c : ℕ → Cn n → ℝ,
      (∀ k, ContDiff ℝ ∞ (c k) ∧ HasCompactSupport (c k) ∧ tsupport (c k) ⊆ V) ∧
      (∀ k, k < N → ∃ O : Set (Cn n), IsOpen O ∧ tsupport (c (k + 1)) ⊆ O ∧
        ∀ z ∈ O, c k z = 1) ∧ c N = ϑ := by
    refine ⟨fun k => if k < N then θ k else ϑ, fun k => ?_, fun k hk => ?_, by simp⟩
    · by_cases hk : k < N
      · simp only [if_pos hk]; exact hθ k
      · simp only [if_neg hk]; exact ⟨hϑ_cd, hϑ_cs, hϑ_sub⟩
    · by_cases hk1 : k + 1 < N
      · obtain ⟨O, hO, hts, h1⟩ := hθ_nest k (by omega)
        refine ⟨O, hO, ?_, fun z hz => ?_⟩
        · simp only [if_pos hk1]; exact hts
        · simp only [if_pos hk]; exact h1 z hz
      · have hkN : k = N - 1 := by omega
        refine ⟨O_last, hO_last, ?_, fun z hz => ?_⟩
        · simp only [if_neg hk1]; exact hK_last
        · simp only [if_pos hk]; rw [hkN]; exact hO_last1 z hz
  -- the bootstrap
  have hall : ∀ k, k ≤ N → StageBound S sys W_reg ε ((k : ℝ) * d) m (c k) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : ((0 : ℕ) : ℝ) * d = 0 := by simp
      rw [h0]
      exact stage_base S sys hsub hε1 hα hreg hcomm (hc 0).1 (hc 0).2.1
        ((hc 0).2.2.trans hVU) m (by linarith)
    | succ k ih =>
      intro hk
      have hk' : k < N := by omega
      have hsucc : ((k + 1 : ℕ) : ℝ) * d = (k : ℝ) * d + d := by push_cast; ring
      have hle : ((k + 1 : ℕ) : ℝ) * d ≤ s + ε := by
        rw [← hNd]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hd0
      have hkd : 0 ≤ (k : ℝ) * d := mul_nonneg (Nat.cast_nonneg k) hd0
      exact stage_step S sys hsub hε1 hα hreg hreg_cl hcomm hV hVU hs hα_loc
        (hc k).1 (hc k).2.1 (hc k).2.2 (hc (k + 1)).1 (hc (k + 1)).2.1 (hc (k + 1)).2.2
        (hc_nest k hk') hkd (by rw [hsucc]; linarith) (by rw [hsucc]; linarith) hle m
        (by linarith) (ih hk'.le)
  have hlast : StageBound S sys W_reg ε (s + ε) m ϑ := by
    have := hall N le_rfl
    rwa [hNd, hcN] at this
  obtain ⟨h1, h2, h3⟩ := stage_final S sys hsub hα hW hreg hconv hϑ_cd hϑ_cs
    (hϑ_sub.trans hVU) (by linarith : 0 ≤ s + ε) m (by linarith) hlast
  have hse : s + ε + ε = s + 2 * ε := by ring
  rw [hse] at h1
  exact ⟨h1, h2, h3⟩

end Bootstrap

/-- **Exit theorem (`pf-p10-kn-subellipticGain`)**: single full pseudolocal `2 * ε`
regularity boost on an admissible chart domain `U ⊆ sys.Uc`, matching the exact signature of
`Catlin.Cited.w9KohnNirenberg`. -/
theorem single_step_two_eps_gain {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C)
    {α W : PQForm n p q}
    (hα : C83.W9.MemL2Form S α) (hW : W ∈ C83.W9.DomQ S p q)
    (hQ1 : ∀ ϕ ∈ C83.W9.DomQ S p q, S.Q1 W ϕ = S.l2Inner α ϕ)
    {ζ ζ₁ : Cn n → ℂ}
    (hζ : C87.IsTestFnOn U ζ) (hζ₁ : C87.IsTestFnOn U ζ₁)
    (hζ_eq : ∀ z ∈ tsupport ζ, ζ₁ z = 1)
    {s : ℝ} (hs : 0 ≤ s)
    (hα_hs : W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => ζ₁ z • α z)) :
    W9KohnNirenberg.MemHsFormOn S.Ω (s + 2 * ε) (fun z => ζ z • W z) := by
  classical
  obtain ⟨hp, hq1, hqn, hε0, -, hU, hU_sub, -⟩ := id hsub
  by_cases hne : (U ∩ S.Ω).Nonempty
  swap
  · -- `ζ • W` vanishes identically on `Ω`
    intro I J
    refine ⟨0, W9KohnNirenberg.memHs_zero _, ?_⟩
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet]
    refine Filter.Eventually.of_forall fun z hz => ?_
    have hζ0 : ζ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hne ⟨z, hζ.2.2 h, hz⟩
    change (0 : ℂ) = ζ z * PQForm.coeff W I J z
    rw [hζ0, zero_mul]
  have hε1 : ε ≤ 1 := BoundaryCoords.eps_le_one_of_subellipticOnOpen hsub hne
  let V₀ : Set (Cn n) := U ∩ { z | ζ₁ z ≠ 0 }
  have hV₀ : IsOpen V₀ := hU.inter (isClosed_singleton.isOpen_compl.preimage hζ₁.1.continuous)
  have hζ_V₀ : tsupport ζ ⊆ V₀ := fun z hz =>
    ⟨hζ.2.2 hz, by change ζ₁ z ≠ 0; rw [hζ_eq z hz]; exact one_ne_zero⟩
  have hα_loc : ∀ ψ : Cn n → ℂ, C87.IsTestFnOn V₀ ψ →
      W9KohnNirenberg.MemHsFormOn S.Ω s (fun z => ψ z • α z) := fun ψ hψ => by
    obtain ⟨qψ, hqψ, hqψ_eq⟩ := testFn_div_of_ne_zero' hU hζ₁ hψ
    intro I J
    have heq : PQForm.coeff (fun z => ψ z • α z) I J =
        fun z => qψ z * PQForm.coeff (fun w => ζ₁ w • α w) I J z := by
      funext z
      change ψ z * PQForm.coeff α I J z = qψ z * (ζ₁ z * PQForm.coeff α I J z)
      rw [← mul_assoc, hqψ_eq z]
    rw [heq]
    exact ChartSobolev.memHsOn_mul_cutoff hs hqψ.1 hqψ.2.1 (hα_hs I J)
  obtain ⟨χ₁, hχ₁_cd, hχ₁_cs, hχ₁_ts, -, hχ₁_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hζ.2.1.isCompact hV₀ hζ_V₀
  have hχ₁C : C87.IsTestFnOn V₀ (fun z => (χ₁ z : ℂ)) :=
    ⟨Complex.ofRealCLM.contDiff.comp hχ₁_cd, hχ₁_cs.comp_left Complex.ofReal_zero,
      (tsupport_comp_subset Complex.ofReal_zero χ₁).trans hχ₁_ts⟩
  have hχ₁U : C87.IsTestFnOn U (fun z => (χ₁ z : ℂ)) :=
    ⟨hχ₁C.1, hχ₁C.2.1, hχ₁C.2.2.trans Set.inter_subset_left⟩
  obtain ⟨hW_tan, hdb_tan, hds_tan⟩ := tangential_bootstrap S sys hsub hε1 hα hW hQ1 hV₀
    Set.inter_subset_left hs hα_loc hχ₁_cd hχ₁_cs hχ₁_ts
  exact NormalRecovery.normal_deriv_from_tangential S sys hU hU_sub hp hq1 hqn hε0 hε1 hα hW hQ1
    hζ hχ₁U (fun z hz => by simp [hχ₁_one z hz]) hs (hα_loc _ hχ₁C) hW_tan hdb_tan hds_tan

end Catlin.Standard.FourierSobolev.KN.SubellipticGain

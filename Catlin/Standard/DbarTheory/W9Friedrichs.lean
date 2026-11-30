import Mathlib
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Catlin.Standard.DbarTheory.Friedrichs
import Catlin.Standard.DbarTheory.W9Hormander
import Catlin.C87.W5a.Dbar
import Catlin.C87.W5a.DbarNeumann
import Catlin.C87.W5a.Hq
import Catlin.C83.W9a.Setting
import Catlin.C83.W9a.Subelliptic
import CConvexGromov.Paper.S18.Lem_18_27_35

/-!
# Catlin.Standard.DbarTheory.W9Friedrichs

Shared `L²` metric-equivalence, localized cutoff, and compactly-supported Friedrichs density
theorems for `[found:W9-friedrichs]` (`Catlin.Cited.w9Friedrichs`), built directly on
`Catlin.Standard.DbarTheory.Friedrichs` and `CConvexGromov.Paper.k35_urysohn`.

## Main declarations

* `metricMeasure`, `w9Density`, `MemMetricL2Form`, `metricL2NormSq`, `MemEuclidL2Form`,
  `euclidL2NormSq`: metric and Euclidean `L²` form predicates matching `Catlin.C83.W9.Setting`
  (when `κ = w9Density n G`) and `Catlin.C87.Setting` (when `κ = C87.metricDensity ∘ G`).
* `exists_fiberMetricNormSq_kappa_equiv`, `exists_metricL2NormSq_bounds`,
  `memMetricL2Form_iff_memEuclidL2Form`: uniform metric-to-Euclidean `L²` equivalence on bounded
  domains `Ω ⊆ ℂⁿ` with smooth positive-definite Hermitian metric near `closure Ω`.
* `w9Friedrichs_euclid`, `w9Friedrichs_euclid_pred`: localized Euclidean Friedrichs density for
  `IsDistributionalDbar` / `IsDistributionalDbarPred` forms vanishing a.e. outside a compact
  subset `K ⊆ U` of an open set `U`.
* `w9Friedrichs_of_density`, `w9Friedrichs_of_density_pred`: metric `L²` versions for any smooth
  positive-definite metric `G` near `closure Ω` and continuous positive volume density `κ`.
* `Catlin.C83.W9.Setting` adapters (`setting_isWeakDbarPred_cutoff`, `setting_l2Inner_cauchySchwarz`,
  `setting_tendsto_l2Inner_left_of_tendsto_l2NormSq`, `setting_isWeakDbar_of_c87SmoothOnClosure`,
  `setting_isWeakDbarPred_of_c87SmoothOnClosure`).
-/

set_option autoImplicit false

open Catlin
open MeasureTheory Filter Topology Function
open scoped ContDiff ComplexConjugate ComplexOrder ENNReal

namespace Catlin.Standard.DbarTheory.W9Friedrichs

/-! ## Section 1: Metric and Euclidean `L²` Spaces and Equivalence -/

section MetricEquiv

variable {n p q : ℕ}

/-- Volume measure `κ dλ` on `ℂⁿ`. -/
noncomputable def metricMeasure (κ : Cn n → ℝ) : Measure (Cn n) :=
  MeasureTheory.volume.withDensity fun z => ENNReal.ofReal (κ z)

/-- Chapter W9 volume density `κ(z) = 2^n det G(z)` (`Catlin.C83.W9.Setting.kappa`). -/
noncomputable def w9Density (n : ℕ) (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (z : Cn n) : ℝ :=
  (2 : ℝ) ^ n * C87.metricDensity (G z)

/-- Membership in `L²_{(p,q)}(Ω, κ dλ)` with fiber metric `G`. -/
def MemMetricL2Form (Ω : Set (Cn n)) (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (κ : Cn n → ℝ)
    (u : PQForm n p q) : Prop :=
  AEStronglyMeasurable u ((metricMeasure κ).restrict Ω) ∧
    IntegrableOn (fun z => C87.fiberMetricNormSq (G z) (u z)) Ω (metricMeasure κ)

/-- Squared metric `L²` norm `∫_Ω |u|_G² κ dλ`. -/
noncomputable def metricL2NormSq (Ω : Set (Cn n)) (G : Cn n → Matrix (Fin n) (Fin n) ℂ)
    (κ : Cn n → ℝ) (u : PQForm n p q) : ℝ :=
  ∫ z in Ω, C87.fiberMetricNormSq (G z) (u z) ∂(metricMeasure κ)

/-- Membership in Euclidean `L²_{(p,q)}(Ω, dλ)`. -/
def MemEuclidL2Form (Ω : Set (Cn n)) (u : PQForm n p q) : Prop :=
  AEStronglyMeasurable u (MeasureTheory.volume.restrict Ω) ∧
    IntegrableOn (fun z => ‖u z‖ ^ 2) Ω MeasureTheory.volume

/-- Squared Euclidean `L²` norm `∫_Ω |u|² dλ`. -/
noncomputable def euclidL2NormSq (Ω : Set (Cn n)) (u : PQForm n p q) : ℝ :=
  ∫ z in Ω, ‖u z‖ ^ 2

@[simp] theorem memMetricL2Form_zero (Ω : Set (Cn n)) (G : Cn n → Matrix (Fin n) (Fin n) ℂ)
    (κ : Cn n → ℝ) : MemMetricL2Form Ω G κ (0 : PQForm n p q) := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  simp [C87.fiberMetricNormSq, C87.fiberMetricInner]

@[simp] theorem memEuclidL2Form_zero (Ω : Set (Cn n)) :
    MemEuclidL2Form Ω (0 : PQForm n p q) := by
  refine ⟨aestronglyMeasurable_const, ?_⟩
  simp

private noncomputable def dummyC87Setting {n : ℕ} (hn : 1 ≤ n)
    (Nhd : Set (Cn n)) (hNhd : IsOpen Nhd)
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ)
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) : C87.Setting n where
  hn := hn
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
  Nhd := Nhd
  isOpen_Nhd := hNhd
  closure_sub := by rw [closure_empty]; exact Set.empty_subset _
  G := G
  smooth_G := hG_smooth
  posDef_G := hG_pos

theorem contDiffOn_inv_G_of_posDef {Nhd : Set (Cn n)} (hNhd : IsOpen Nhd)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) (j k : Fin n) :
    ContDiffOn ℝ ∞ (fun z => (G z)⁻¹ j k) Nhd := by
  by_cases hn : 1 ≤ n
  · exact (dummyC87Setting hn Nhd hNhd G hG_smooth hG_pos).contDiffOn_inv_G j k
  · have hn0 : n = 0 := by omega
    subst hn0
    exact Fin.elim0 j

theorem w9Density_pos {Nhd : Set (Cn n)} {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {z : Cn n} (hz : z ∈ Nhd) :
    0 < w9Density n G z :=
  mul_pos (by positivity) (C87.metricDensity_pos (hG_pos z hz))

theorem contDiffOn_w9Density {Nhd : Set (Cn n)} (hNhd : IsOpen Nhd)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) :
    ContDiffOn ℝ ∞ (w9Density n G) Nhd := by
  by_cases hn : 1 ≤ n
  · exact contDiffOn_const.mul
      (dummyC87Setting hn Nhd hNhd G hG_smooth hG_pos).contDiffOn_kappa
  · have hn0 : n = 0 := by omega
    subst hn0
    have hconst : w9Density 0 G = fun _ => 1 := by
      funext z
      simp [w9Density, C87.metricDensity, Matrix.det_isEmpty]
    rw [hconst]
    exact contDiffOn_const

private theorem fiberMetricNormSq_smul (G : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (f : FormFiber n p q) :
    C87.fiberMetricNormSq G (c • f) = ‖c‖ ^ 2 * C87.fiberMetricNormSq G f := by
  change (C87.fiberMetricInner G (c • f) (c • f)).re =
    ‖c‖ ^ 2 * (C87.fiberMetricInner G f f).re
  rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right, ← mul_assoc,
    mul_comm c (starRingEnd ℂ c), Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private theorem fiberMetricNormSq_real_smul (G : Matrix (Fin n) (Fin n) ℂ) (r : ℝ)
    (f : FormFiber n p q) :
    C87.fiberMetricNormSq G (r • f) = r ^ 2 * C87.fiberMetricNormSq G f := by
  have hr : r • f = ((r : ℂ) • f) := by
    apply FormFiber.ext
    intro I₀ I
    rfl
  rw [hr, fiberMetricNormSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private noncomputable def weightedFiberNorm (G : Cn n → Matrix (Fin n) (Fin n) ℂ)
    (κ : Cn n → ℝ) (p q : ℕ) (x : Cn n × FormFiber n p q) : ℝ :=
  C87.fiberMetricNormSq (G x.1) x.2 * κ x.1

private theorem continuousOn_weightedFiberNorm {Ω Nhd : Set (Cn n)} (hNhd : IsOpen Nhd)
    (hcl : closure Ω ⊆ Nhd) {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ (closure Ω)) :
    ContinuousOn (weightedFiberNorm G κ p q) (closure Ω ×ˢ Set.univ) := by
  have hinv : ∀ j k : Fin n, ContinuousOn (fun z => (G z)⁻¹ j k) (closure Ω) := fun j k =>
    ((contDiffOn_inv_G_of_posDef hNhd hG_smooth hG_pos j k).mono hcl).continuousOn
  have hinner : ContinuousOn
      (fun x : Cn n × FormFiber n p q => C87.fiberMetricInner (G x.1) x.2 x.2)
      (closure Ω ×ˢ Set.univ) := by
    unfold C87.fiberMetricInner
    refine continuousOn_finsetSum Finset.univ fun I _ =>
      continuousOn_finsetSum Finset.univ fun I' _ =>
      continuousOn_finsetSum Finset.univ fun J _ =>
      continuousOn_finsetSum Finset.univ fun J' _ => ?_
    have hdet1 : ContinuousOn
        (fun x : Cn n × FormFiber n p q =>
          (((G x.1)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
        (closure Ω ×ˢ Set.univ) := by
      have h1 : ContinuousOn
          (fun z => (((G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
          (closure Ω) := by
        have heq : (fun z => (((G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin p),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ a : Fin p, (G z)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
          funext z
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [heq]
        exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd Finset.univ fun a _ => hinv _ _)
      exact h1.comp continuous_fst.continuousOn fun _ hx => hx.1
    have hdet2 : ContinuousOn
        (fun x : Cn n × FormFiber n p q =>
          (((G x.1)⁻¹).submatrix J.toTuple J'.toTuple).det)
        (closure Ω ×ˢ Set.univ) := by
      have h2 : ContinuousOn
          (fun z => (((G z)⁻¹).submatrix J.toTuple J'.toTuple).det)
          (closure Ω) := by
        have heq : (fun z => (((G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
            fun z => ∑ σ : Equiv.Perm (Fin q),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ b : Fin q, (G z)⁻¹ (J.toTuple (σ b)) (J'.toTuple b) := by
          funext z
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [heq]
        exact continuousOn_finsetSum Finset.univ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd Finset.univ fun b _ => hinv _ _)
      exact h2.comp continuous_fst.continuousOn fun _ hx => hx.1
    have hf1 : ContinuousOn (fun x : Cn n × FormFiber n p q => FormFiber.coeff x.2 I J)
        (closure Ω ×ˢ Set.univ) :=
      ((EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp
        continuous_snd).continuousOn
    have hf2 : ContinuousOn
        (fun x : Cn n × FormFiber n p q => starRingEnd ℂ (FormFiber.coeff x.2 I' J'))
        (closure Ω ×ˢ Set.univ) :=
      (Complex.conjCLE.continuous.comp
        ((EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).continuous.comp
          continuous_snd)).continuousOn
    exact ((hdet1.mul hdet2).mul hf1).mul hf2
  have hnorm : ContinuousOn
      (fun x : Cn n × FormFiber n p q => C87.fiberMetricNormSq (G x.1) x.2)
      (closure Ω ×ˢ Set.univ) :=
    Complex.reCLM.continuous.comp_continuousOn hinner
  have hkap : ContinuousOn (fun x : Cn n × FormFiber n p q => κ x.1)
      (closure Ω ×ˢ Set.univ) :=
    hκ_cont.comp continuous_fst.continuousOn fun _ hx => hx.1
  exact hnorm.mul hkap

private theorem weightedFiberNorm_bounds_of_sphere {Ω Nhd : Set (Cn n)}
    (hcl : closure Ω ⊆ Nhd) {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) (κ : Cn n → ℝ) {c₁ c₂ : ℝ}
    (hmin : ∀ z ∈ closure Ω, ∀ u : FormFiber n p q, ‖u‖ = 1 →
      c₁ ≤ weightedFiberNorm G κ p q (z, u))
    (hmax : ∀ z ∈ closure Ω, ∀ u : FormFiber n p q, ‖u‖ = 1 →
      weightedFiberNorm G κ p q (z, u) ≤ c₂)
    {z : Cn n} (hz : z ∈ closure Ω) (f : FormFiber n p q) :
    c₁ * ‖f‖ ^ 2 ≤ C87.fiberMetricNormSq (G z) f * κ z ∧
      C87.fiberMetricNormSq (G z) f * κ z ≤ c₂ * ‖f‖ ^ 2 := by
  by_cases hf : f = 0
  · subst hf
    have h0 : C87.fiberMetricNormSq (G z) (0 : FormFiber n p q) = 0 :=
      (C87.fiberMetricNormSq_eq_zero_iff (hG_pos z (hcl hz)) 0).mpr rfl
    simp [h0]
  · have hnf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    set u : FormFiber n p q := (‖f‖⁻¹ : ℝ) • f
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnf_pos.le),
        inv_mul_cancel₀ hnf_pos.ne']
    have hu_eq : f = ‖f‖ • u := by
      dsimp [u]
      rw [smul_smul, mul_inv_cancel₀ hnf_pos.ne', one_smul]
    have hscale : C87.fiberMetricNormSq (G z) f = ‖f‖ ^ 2 * C87.fiberMetricNormSq (G z) u := by
      have h := fiberMetricNormSq_real_smul (G z) ‖f‖ u
      rwa [← hu_eq] at h
    have hlow : c₁ * ‖f‖ ^ 2 ≤ weightedFiberNorm G κ p q (z, u) * ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hmin z hz u hu_norm) (sq_nonneg ‖f‖)
    have hhigh : weightedFiberNorm G κ p q (z, u) * ‖f‖ ^ 2 ≤ c₂ * ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hmax z hz u hu_norm) (sq_nonneg ‖f‖)
    have heq : weightedFiberNorm G κ p q (z, u) * ‖f‖ ^ 2 =
        C87.fiberMetricNormSq (G z) f * κ z := by
      dsimp [weightedFiberNorm]
      rw [hscale]
      ring
    rw [heq] at hlow hhigh
    exact ⟨hlow, hhigh⟩

/-- Uniform pointwise equivalence between `fiberMetricNormSq (G z) f * κ z` and `‖f‖ ^ 2` on
`closure Ω`. -/
theorem exists_fiberMetricNormSq_kappa_equiv {Ω Nhd : Set (Cn n)} (hb : Bornology.IsBounded Ω)
    (hNhd : IsOpen Nhd) (hcl : closure Ω ⊆ Nhd) {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ (closure Ω))
    (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z) (p q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ z ∈ closure Ω, ∀ f : FormFiber n p q,
        c₁ * ‖f‖ ^ 2 ≤ C87.fiberMetricNormSq (G z) f * κ z ∧
          C87.fiberMetricNormSq (G z) f * κ z ≤ c₂ * ‖f‖ ^ 2 := by
  by_cases hne : (closure Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1).Nonempty
  · have hK_cpt : IsCompact (closure Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1) :=
      hb.isCompact_closure.prod (isCompact_sphere 0 1)
    have hK_sub : closure Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1 ⊆
        closure Ω ×ˢ Set.univ :=
      Set.prod_mono subset_rfl (Set.subset_univ _)
    have hcont : ContinuousOn (weightedFiberNorm G κ p q)
        (closure Ω ×ˢ Metric.sphere (0 : FormFiber n p q) 1) :=
      (continuousOn_weightedFiberNorm hNhd hcl hG_smooth hG_pos hκ_cont).mono hK_sub
    obtain ⟨x_min, hx_min, hmin⟩ := hK_cpt.exists_isMinOn hne hcont
    obtain ⟨x_max, hx_max, hmax⟩ := hK_cpt.exists_isMaxOn hne hcont
    have hx_min_sphere : x_min.2 ≠ 0 := by
      intro h0
      have h1 : ‖x_min.2‖ = 1 := mem_sphere_zero_iff_norm.mp hx_min.2
      simp [h0] at h1
    have hpos_fib : 0 < C87.fiberMetricNormSq (G x_min.1) x_min.2 := by
      have hpd := hG_pos x_min.1 (hcl hx_min.1)
      have hge := C87.fiberMetricNormSq_nonneg hpd x_min.2
      have hne0 : C87.fiberMetricNormSq (G x_min.1) x_min.2 ≠ 0 := by
        intro h0
        exact hx_min_sphere ((C87.fiberMetricNormSq_eq_zero_iff hpd x_min.2).mp h0)
      exact lt_of_le_of_ne hge (Ne.symm hne0)
    have hpos_kap : 0 < κ x_min.1 := hκ_pos x_min.1 hx_min.1
    refine ⟨weightedFiberNorm G κ p q x_min, weightedFiberNorm G κ p q x_max,
      mul_pos hpos_fib hpos_kap, hmin hx_max, fun z hz f => ?_⟩
    exact weightedFiberNorm_bounds_of_sphere hcl hG_pos κ
      (fun z' hz' u hu => hmin ⟨hz', mem_sphere_zero_iff_norm.mpr hu⟩)
      (fun z' hz' u hu => hmax ⟨hz', mem_sphere_zero_iff_norm.mpr hu⟩) hz f
  · refine ⟨1, 1, one_pos, le_rfl, fun z hz f => ?_⟩
    refine weightedFiberNorm_bounds_of_sphere hcl hG_pos κ ?_ ?_ hz f
    · intro z' hz' u hu
      exfalso
      exact hne ⟨(z', u), hz', mem_sphere_zero_iff_norm.mpr hu⟩
    · intro z' hz' u hu
      exfalso
      exact hne ⟨(z', u), hz', mem_sphere_zero_iff_norm.mpr hu⟩

theorem metricMeasure_restrict_eq_withDensity {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (κ : Cn n → ℝ) :
    (metricMeasure κ).restrict Ω =
      (MeasureTheory.volume.restrict Ω).withDensity (fun z => ENNReal.ofReal (κ z)) := by
  rw [metricMeasure, MeasureTheory.restrict_withDensity hΩ.measurableSet]

theorem metricMeasure_restrict_ac_volume {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (κ : Cn n → ℝ) :
    (metricMeasure κ).restrict Ω ≪ MeasureTheory.volume.restrict Ω := by
  rw [metricMeasure_restrict_eq_withDensity hΩ κ]
  exact MeasureTheory.withDensity_absolutelyContinuous _ _

theorem volume_restrict_ac_metricMeasure {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {κ : Cn n → ℝ}
    (hκ_cont : ContinuousOn κ (closure Ω)) (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z) :
    MeasureTheory.volume.restrict Ω ≪ (metricMeasure κ).restrict Ω := by
  refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_
  rw [metricMeasure_restrict_eq_withDensity hΩ κ] at h0
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (κ z))
      (MeasureTheory.volume.restrict Ω) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hκ_cont.mono subset_closure).aemeasurable hΩ.measurableSet)
  rw [MeasureTheory.withDensity_apply_eq_zero' hkap_m] at h0
  have hsub : s ∩ Ω ⊆ {z | ENNReal.ofReal (κ z) ≠ 0} ∩ s := by
    intro z hzs
    exact ⟨ne_of_gt (ENNReal.ofReal_pos.mpr (hκ_pos z (subset_closure hzs.2))), hzs.1⟩
  have h0_inter : (MeasureTheory.volume.restrict Ω) (s ∩ Ω) = 0 :=
    MeasureTheory.measure_mono_null hsub h0
  rwa [MeasureTheory.Measure.restrict_apply (hs.inter hΩ.measurableSet),
    Set.inter_assoc, Set.inter_self,
    ← MeasureTheory.Measure.restrict_apply hs] at h0_inter

theorem aestronglyMeasurable_metricMeasure_iff {E : Type*} [TopologicalSpace E]
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {κ : Cn n → ℝ}
    (hκ_cont : ContinuousOn κ (closure Ω)) (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z)
    {f : Cn n → E} :
    AEStronglyMeasurable f ((metricMeasure κ).restrict Ω) ↔
      AEStronglyMeasurable f (MeasureTheory.volume.restrict Ω) :=
  ⟨fun h => h.mono_ac (volume_restrict_ac_metricMeasure hΩ hκ_cont hκ_pos),
    fun h => h.mono_ac (metricMeasure_restrict_ac_volume hΩ κ)⟩

theorem aestronglyMeasurable_pqform_iff_coeff {Ω : Set (Cn n)} {u : PQForm n p q} :
    AEStronglyMeasurable u (MeasureTheory.volume.restrict Ω) ↔
      ∀ I₀ I, AEStronglyMeasurable (PQForm.coeff u I₀ I) (MeasureTheory.volume.restrict Ω) := by
  constructor
  · intro hu I₀ I
    exact (EuclideanSpace.proj (I₀, I) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable
      hu
  · intro hc
    have hc_pi : AEMeasurable
        (fun z (IJ : FormIdx n p q) => PQForm.coeff u IJ.1 IJ.2 z)
        (MeasureTheory.volume.restrict Ω) :=
      aemeasurable_pi_iff.mpr fun IJ => (hc IJ.1 IJ.2).aemeasurable
    have hu_ae : AEMeasurable u (MeasureTheory.volume.restrict Ω) := by
      have heq : u = (fun f : FormIdx n p q → ℂ => WithLp.toLp 2 f) ∘
          fun z (IJ : FormIdx n p q) => PQForm.coeff u IJ.1 IJ.2 z := by
        funext z
        apply FormFiber.ext
        intro I₀ I
        rfl
      rw [heq]
      exact (PiLp.continuous_toLp (p := (2 : ℝ≥0∞))
        (fun _ : FormIdx n p q => ℂ)).measurable.comp_aemeasurable hc_pi
    exact hu_ae.aestronglyMeasurable

theorem integrableOn_metricMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {κ : Cn n → ℝ}
    (hκ_cont : ContinuousOn κ (closure Ω)) (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z)
    {f : Cn n → E} :
    IntegrableOn f Ω (metricMeasure κ) ↔
      IntegrableOn (fun z => κ z • f z) Ω MeasureTheory.volume := by
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (κ z))
      (MeasureTheory.volume.restrict Ω) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hκ_cont.mono subset_closure).aemeasurable hΩ.measurableSet)
  have hkap_lt : ∀ᵐ z ∂(MeasureTheory.volume.restrict Ω),
      ENNReal.ofReal (κ z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [IntegrableOn, IntegrableOn, metricMeasure_restrict_eq_withDensity hΩ κ,
    integrable_withDensity_iff_integrable_smul₀' hkap_m hkap_lt]
  refine integrable_congr ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
  rw [ENNReal.toReal_ofReal (hκ_pos z (subset_closure hz)).le]

theorem setIntegral_metricMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {κ : Cn n → ℝ}
    (hκ_cont : ContinuousOn κ (closure Ω)) (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z)
    (f : Cn n → E) :
    (∫ z in Ω, f z ∂(metricMeasure κ)) = ∫ z in Ω, κ z • f z := by
  have hkap_m : AEMeasurable (fun z => ENNReal.ofReal (κ z))
      (MeasureTheory.volume.restrict Ω) :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      ((hκ_cont.mono subset_closure).aemeasurable hΩ.measurableSet)
  have hkap_lt : ∀ᵐ z ∂(MeasureTheory.volume.restrict Ω),
      ENNReal.ofReal (κ z) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [metricMeasure_restrict_eq_withDensity hΩ κ,
    integral_withDensity_eq_integral_toReal_smul₀ hkap_m hkap_lt f]
  refine setIntegral_congr_ae hΩ.measurableSet ?_
  filter_upwards with z hz
  rw [ENNReal.toReal_ofReal (hκ_pos z (subset_closure hz)).le]

private theorem aesm_finset_sum_complex {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → Cn n → ℂ} {μ : Measure (Cn n)}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun z => ∑ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | insert i s' ha ih =>
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun z => ∑ j ∈ insert i s', f j z) = fun z => f i z + ∑ j ∈ s', f j z := by
      funext z; exact Finset.sum_insert ha
    rw [heq]
    exact h1.add h2

private theorem aesm_finset_prod_complex {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → Cn n → ℂ} {μ : Measure (Cn n)}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun z => ∏ i ∈ s, f i z) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | insert i s' ha ih =>
    have h1 := hf i (Finset.mem_insert_self i s')
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun z => ∏ j ∈ insert i s', f j z) = fun z => f i z * ∏ j ∈ s', f j z := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact h1.mul h2

private theorem integrableOn_finset_sum_fn {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {f : ι → Cn n → ℝ} {Ω : Set (Cn n)} {μ : Measure (Cn n)}
    (hf : ∀ i ∈ s, IntegrableOn (f i) Ω μ) :
    IntegrableOn (fun z => ∑ i ∈ s, f i z) Ω μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IntegrableOn]
  | insert i s' ha ih =>
    have h1 : IntegrableOn (f i) Ω μ := hf i (Finset.mem_insert_self i s')
    have h2 : IntegrableOn (fun z => ∑ j ∈ s', f j z) Ω μ :=
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hadd : (fun z => ∑ j ∈ insert i s', f j z) = fun z => f i z + ∑ j ∈ s', f j z := by
      funext z
      exact Finset.sum_insert ha
    rw [hadd]
    exact h1.add h2

private theorem aestronglyMeasurable_fiberMetricInner {Ω Nhd : Set (Cn n)} (hΩ : IsOpen Ω)
    (hNhd : IsOpen Nhd) (hcl : closure Ω ⊆ Nhd) {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {u v : PQForm n p q}
    (hu : AEStronglyMeasurable u (MeasureTheory.volume.restrict Ω))
    (hv : AEStronglyMeasurable v (MeasureTheory.volume.restrict Ω)) :
    AEStronglyMeasurable (fun z => C87.fiberMetricInner (G z) (u z) (v z))
      (MeasureTheory.volume.restrict Ω) := by
  have hcu := aestronglyMeasurable_pqform_iff_coeff.mp hu
  have hcv := aestronglyMeasurable_pqform_iff_coeff.mp hv
  unfold C87.fiberMetricInner
  refine aesm_finset_sum_complex Finset.univ fun (I : MultiIdx n p) _ =>
    aesm_finset_sum_complex Finset.univ fun (I' : MultiIdx n p) _ =>
    aesm_finset_sum_complex Finset.univ fun (J : MultiIdx n q) _ =>
    aesm_finset_sum_complex Finset.univ fun (J' : MultiIdx n q) _ => ?_
  have hinv_m : ∀ j k : Fin n,
      AEStronglyMeasurable (fun z => (G z)⁻¹ j k) (MeasureTheory.volume.restrict Ω) := fun j k =>
    (((contDiffOn_inv_G_of_posDef hNhd hG_smooth hG_pos j k).mono
      (subset_closure.trans hcl)).continuousOn).aestronglyMeasurable hΩ.measurableSet
  have hdet1 : AEStronglyMeasurable
      (fun z => (((G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
      (MeasureTheory.volume.restrict Ω) := by
    have heq : (fun z => (((G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ a : Fin p, (G z)⁻¹ (I'.toTuple a) (I.toTuple (σ a)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact aesm_finset_sum_complex Finset.univ fun (σ : Equiv.Perm (Fin p)) _ =>
      aestronglyMeasurable_const.mul
        (aesm_finset_prod_complex Finset.univ fun (a : Fin p) _ => hinv_m _ _)
  have hdet2 : AEStronglyMeasurable
      (fun z => (((G z)⁻¹).submatrix J.toTuple J'.toTuple).det)
      (MeasureTheory.volume.restrict Ω) := by
    have heq : (fun z => (((G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ b : Fin q, (G z)⁻¹ (J.toTuple (σ b)) (J'.toTuple b) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact aesm_finset_sum_complex Finset.univ fun (σ : Equiv.Perm (Fin q)) _ =>
      aestronglyMeasurable_const.mul
        (aesm_finset_prod_complex Finset.univ fun (b : Fin q) _ => hinv_m _ _)
  exact ((hdet1.mul hdet2).mul (hcu I J)).mul
    (Complex.conjCLE.continuous.comp_aestronglyMeasurable (hcv I' J'))

private theorem aesm_kappa_mul_fiberMetricNormSq {Ω Nhd : Set (Cn n)} (hΩ : IsOpen Ω)
    (hNhd : IsOpen Nhd) (hcl : closure Ω ⊆ Nhd) {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ (closure Ω))
    {u : PQForm n p q} (hu : AEStronglyMeasurable u (MeasureTheory.volume.restrict Ω)) :
    AEStronglyMeasurable (fun z => κ z * C87.fiberMetricNormSq (G z) (u z))
      (MeasureTheory.volume.restrict Ω) := by
  have hnorm : AEStronglyMeasurable (fun z => C87.fiberMetricNormSq (G z) (u z))
      (MeasureTheory.volume.restrict Ω) :=
    Complex.reCLM.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_fiberMetricInner hΩ hNhd hcl hG_smooth hG_pos hu hu)
  have hkap : AEStronglyMeasurable κ (MeasureTheory.volume.restrict Ω) :=
    (hκ_cont.mono subset_closure).aestronglyMeasurable hΩ.measurableSet
  exact hkap.mul hnorm

theorem memEuclidL2Form_iff_memLp_coeff {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {u : PQForm n p q} :
    MemEuclidL2Form Ω u ↔
      ∀ I₀ I, MemLp (Ω.indicator (PQForm.coeff u I₀ I)) 2 MeasureTheory.volume := by
  constructor
  · rintro ⟨hu_m, hu_int⟩ I₀ I
    have hcoeff_m : AEStronglyMeasurable (PQForm.coeff u I₀ I)
        (MeasureTheory.volume.restrict Ω) :=
      (aestronglyMeasurable_pqform_iff_coeff.mp hu_m) I₀ I
    have hle : IntegrableOn (fun z => ‖PQForm.coeff u I₀ I z‖ ^ 2) Ω MeasureTheory.volume := by
      refine hu_int.mono' (hcoeff_m.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z _
      have hterm_le : ‖PQForm.coeff u I₀ I z‖ ^ 2 ≤ ‖u z‖ ^ 2 := by
        rw [FormFiber.norm_sq_eq,
          ← Fintype.sum_prod_type' (fun A B => ‖FormFiber.coeff (u z) A B‖ ^ 2)]
        exact Finset.single_le_sum (f := fun IJ : FormIdx n p q => ‖FormFiber.coeff (u z) IJ.1 IJ.2‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (I₀, I))
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using hterm_le
    exact (memLp_indicator_two_iff hΩ.measurableSet).mpr ⟨hcoeff_m, hle⟩
  · intro hlp
    have hcoeff_m : ∀ I₀ I, AEStronglyMeasurable (PQForm.coeff u I₀ I)
        (MeasureTheory.volume.restrict Ω) := fun I₀ I =>
      ((memLp_indicator_two_iff hΩ.measurableSet).mp (hlp I₀ I)).1
    have hu_m := aestronglyMeasurable_pqform_iff_coeff.mpr hcoeff_m
    have hcoeff_int : ∀ IJ : FormIdx n p q,
        IntegrableOn (fun z => ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2) Ω MeasureTheory.volume :=
      fun IJ => ((memLp_indicator_two_iff hΩ.measurableSet).mp (hlp IJ.1 IJ.2)).2
    have hnorm_int : IntegrableOn (fun z => ‖u z‖ ^ 2) Ω MeasureTheory.volume := by
      have heq : (fun z => ‖u z‖ ^ 2) =
          fun z => ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by
        funext z
        rw [FormFiber.norm_sq_eq,
          ← Fintype.sum_prod_type' (fun A B => ‖FormFiber.coeff (u z) A B‖ ^ 2)]
        rfl
      rw [heq]
      exact integrableOn_finset_sum_fn Finset.univ fun IJ _ => hcoeff_int IJ
    exact ⟨hu_m, hnorm_int⟩

theorem memMetricL2Form_iff_memEuclidL2Form {Ω Nhd : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hNhd : IsOpen Nhd) (hcl : closure Ω ⊆ Nhd)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ (closure Ω))
    (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z) {u : PQForm n p q} :
    MemMetricL2Form Ω G κ u ↔ MemEuclidL2Form Ω u := by
  obtain ⟨c₁, c₂, hc₁, _, hbd⟩ :=
    exists_fiberMetricNormSq_kappa_equiv hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos p q
  constructor
  · rintro ⟨hu_m, hu_int⟩
    have hu_m' : AEStronglyMeasurable u (MeasureTheory.volume.restrict Ω) :=
      (aestronglyMeasurable_metricMeasure_iff hΩ hκ_cont hκ_pos).mp hu_m
    have hint_k : IntegrableOn (fun z => κ z * C87.fiberMetricNormSq (G z) (u z)) Ω
        MeasureTheory.volume := by
      simpa [smul_eq_mul] using (integrableOn_metricMeasure_iff hΩ hκ_cont hκ_pos).mp hu_int
    have hnorm_int : IntegrableOn (fun z => ‖u z‖ ^ 2) Ω MeasureTheory.volume := by
      refine (hint_k.const_mul c₁⁻¹).mono' (hu_m'.norm.pow 2) ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      have hfib_le := (hbd z (subset_closure hz) (u z)).1
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      calc ‖u z‖ ^ 2 ≤ c₁⁻¹ * (C87.fiberMetricNormSq (G z) (u z) * κ z) := by
            rw [inv_mul_eq_div, le_div_iff₀ hc₁, mul_comm (‖u z‖ ^ 2) c₁]
            exact hfib_le
        _ = c₁⁻¹ * (κ z * C87.fiberMetricNormSq (G z) (u z)) := by ring
    exact ⟨hu_m', hnorm_int⟩
  · rintro ⟨hu_m, hu_int⟩
    refine ⟨(aestronglyMeasurable_metricMeasure_iff hΩ hκ_cont hκ_pos).mpr hu_m, ?_⟩
    rw [integrableOn_metricMeasure_iff hΩ hκ_cont hκ_pos]
    change IntegrableOn (fun z => κ z * C87.fiberMetricNormSq (G z) (u z)) Ω MeasureTheory.volume
    refine (hu_int.const_mul c₂).mono'
      (aesm_kappa_mul_fiberMetricNormSq hΩ hNhd hcl hG_smooth hG_pos hκ_cont hu_m) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    have hlow : 0 ≤ κ z * C87.fiberMetricNormSq (G z) (u z) := by
      rw [mul_comm]
      exact (mul_nonneg hc₁.le (sq_nonneg ‖u z‖)).trans (hbd z (subset_closure hz) (u z)).1
    rw [Real.norm_of_nonneg hlow, mul_comm (κ z)]
    exact (hbd z (subset_closure hz) (u z)).2

theorem memMetricL2Form_iff_memLp_coeff {Ω Nhd : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hNhd : IsOpen Nhd) (hcl : closure Ω ⊆ Nhd)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ (closure Ω))
    (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z) {u : PQForm n p q} :
    MemMetricL2Form Ω G κ u ↔
      ∀ I₀ I, MemLp (Ω.indicator (PQForm.coeff u I₀ I)) 2 MeasureTheory.volume :=
  (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).trans
    (memEuclidL2Form_iff_memLp_coeff hΩ)

theorem memEuclidL2Form_sub {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {u v : PQForm n p q}
    (hu : MemEuclidL2Form Ω u) (hv : MemEuclidL2Form Ω v) :
    MemEuclidL2Form Ω (u - v) := by
  rw [memEuclidL2Form_iff_memLp_coeff hΩ] at hu hv ⊢
  intro I₀ I
  have heq : Ω.indicator (PQForm.coeff (u - v) I₀ I) =
      Ω.indicator (PQForm.coeff u I₀ I) - Ω.indicator (PQForm.coeff v I₀ I) := by
    funext z
    by_cases hz : z ∈ Ω <;> simp [hz, PQForm.coeff]
  rw [heq]
  exact (hu I₀ I).sub (hv I₀ I)

theorem memEuclidL2Form_of_continuousOn_closure {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : PQForm n p q} (hu : ContinuousOn u (closure Ω)) :
    MemEuclidL2Form Ω u := by
  have hm : AEStronglyMeasurable u (MeasureTheory.volume.restrict Ω) :=
    (hu.mono subset_closure).aestronglyMeasurable hΩ.measurableSet
  have hint : IntegrableOn (fun z => ‖u z‖ ^ 2) Ω MeasureTheory.volume :=
    ((hu.norm.pow 2).integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  exact ⟨hm, hint⟩

theorem memEuclidL2Form_of_continuous_bounded {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : PQForm n p q} (hu : Continuous u) :
    MemEuclidL2Form Ω u :=
  memEuclidL2Form_of_continuousOn_closure hΩ hb hu.continuousOn

theorem metricL2NormSq_nonneg {Ω Nhd : Set (Cn n)} (hΩ : IsOpen Ω) (hcl : closure Ω ⊆ Nhd)
    (G : Cn n → Matrix (Fin n) (Fin n) ℂ) (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) (κ : Cn n → ℝ)
    (u : PQForm n p q) : 0 ≤ metricL2NormSq Ω G κ u := by
  refine setIntegral_nonneg hΩ.measurableSet fun z hz => ?_
  exact C87.fiberMetricNormSq_nonneg (hG_pos z (hcl (subset_closure hz))) (u z)

theorem euclidL2NormSq_nonneg (Ω : Set (Cn n)) (u : PQForm n p q) :
    0 ≤ euclidL2NormSq Ω u :=
  integral_nonneg fun _ => sq_nonneg _

theorem exists_metricL2NormSq_bounds {Ω Nhd : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hNhd : IsOpen Nhd) (hcl : closure Ω ⊆ Nhd)
    {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ (closure Ω))
    (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z) (p q : ℕ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ u : PQForm n p q, MemMetricL2Form Ω G κ u →
      c₁ * euclidL2NormSq Ω u ≤ metricL2NormSq Ω G κ u ∧
        metricL2NormSq Ω G κ u ≤ c₂ * euclidL2NormSq Ω u := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ :=
    exists_fiberMetricNormSq_kappa_equiv hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos p q
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun u hu => ?_⟩
  have hu_e := (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mp hu
  have hl2_eq : metricL2NormSq Ω G κ u =
      ∫ z in Ω, C87.fiberMetricNormSq (G z) (u z) * κ z := by
    rw [metricL2NormSq, setIntegral_metricMeasure_eq hΩ hκ_cont hκ_pos]
    refine setIntegral_congr_ae hΩ.measurableSet ?_
    filter_upwards with z _
    rw [smul_eq_mul, mul_comm]
  have hfib_int : IntegrableOn (fun z => C87.fiberMetricNormSq (G z) (u z) * κ z) Ω
      MeasureTheory.volume := by
    have h0 := (integrableOn_metricMeasure_iff hΩ hκ_cont hκ_pos).mp hu.2
    refine h0.congr_fun (fun z _ => by dsimp only; rw [smul_eq_mul, mul_comm]) hΩ.measurableSet
  rw [hl2_eq]
  change c₁ * (∫ z in Ω, ‖u z‖ ^ 2) ≤ ∫ z in Ω, C87.fiberMetricNormSq (G z) (u z) * κ z ∧
    ∫ z in Ω, C87.fiberMetricNormSq (G z) (u z) * κ z ≤ c₂ * (∫ z in Ω, ‖u z‖ ^ 2)
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · refine setIntegral_mono_ae_restrict (hu_e.2.const_mul c₁) hfib_int ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact (hbd z (subset_closure hz) (u z)).1
  · refine setIntegral_mono_ae_restrict hfib_int (hu_e.2.const_mul c₂) ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
    exact (hbd z (subset_closure hz) (u z)).2

end MetricEquiv

/-! ## Section 2: Localized Compactly-Supported Friedrichs Approximation -/

section LocalizedFriedrichs

variable {n p q s : ℕ}

private theorem koszulSign_sq (p : ℕ) : koszulSign p ^ 2 = 1 := by
  unfold koszulSign
  simp [sq, ← pow_add]

private theorem norm_koszulSign (p : ℕ) : ‖koszulSign p‖ = 1 := by
  unfold koszulSign
  simp

private theorem dbarCoord_eq_classicalDbarCoeff (u : PQForm n p s) :
    C87.dbarCoord u =
      PQForm.ofCoeff fun I₀ J z =>
        koszulSign p * CConvexGromov.classicalDbarCoeff (PQForm.coeff u I₀) J z := by
  apply PQForm.ext
  intro I₀ J
  funext z
  simp [C87.dbarCoord, CConvexGromov.classicalDbarCoeff, dzbar_eq_dbarPartial]

private theorem isWeakDbarOn_of_distributional {Ω : Set (Cn n)}
    {v : PQForm n p s} {g : PQForm n p (s + 1)}
    (hv_lp : ∀ I₀ I, MemLp (Ω.indicator (PQForm.coeff v I₀ I)) 2 MeasureTheory.volume)
    (hg_lp : ∀ I₀ J, MemLp (Ω.indicator (PQForm.coeff g I₀ J)) 2 MeasureTheory.volume)
    (hdbar : Hormander.IsDistributionalDbar Ω v g) (I₀ : MultiIdx n p) :
    IsWeakDbarOn Ω (fun I => PQForm.coeff v I₀ I)
      (fun J z => koszulSign p * PQForm.coeff g I₀ J z) := by
  refine ⟨hv_lp I₀, fun J => ?_, fun J ψ hψ => ?_⟩
  · have hind : Ω.indicator (fun z => koszulSign p * PQForm.coeff g I₀ J z) =
        koszulSign p • Ω.indicator (PQForm.coeff g I₀ J) := by
      funext z
      by_cases hz : z ∈ Ω <;> simp [hz]
    rw [hind]
    exact (hg_lp I₀ J).const_smul (koszulSign p)
  · have heq : (fun z => koszulSign p * PQForm.coeff g I₀ J z * ψ z) =
        fun z => koszulSign p * (PQForm.coeff g I₀ J z * ψ z) := by
      funext z; ring
    rw [heq, integral_const_mul, hdbar I₀ J ψ hψ, mul_neg, ← mul_assoc, ← sq,
      koszulSign_sq, one_mul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
    have hfn : (fun z => PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z *
          CConvexGromov.dbarPartial k.1 ψ z) =
        fun z => PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
      funext z; rw [dzbar_eq_dbarPartial]
    rw [hfn]

private theorem dzbar_mul {k : Fin n} {f g : Cn n → ℂ} {z : Cn n}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    dzbar k (fun w => f w * g w) z = dzbar k f z * g z + f z * dzbar k g z := by
  unfold dzbar dzbarDir
  simp [fderiv_fun_mul hf hg]
  ring

private theorem dbarCoord_smul {θ : Cn n → ℂ} {u : PQForm n p s}
    (hθ : ContDiff ℝ 1 θ) (hu : ContDiff ℝ 1 u) (I₀ : MultiIdx n p)
    (J : MultiIdx n (s + 1)) (z : Cn n) :
    PQForm.coeff (C87.dbarCoord (fun w => θ w • u w)) I₀ J z =
      θ z * PQForm.coeff (C87.dbarCoord u) I₀ J z +
        koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 θ z * PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2) z := by
  have hdθ : DifferentiableAt ℝ θ z := (hθ.differentiable one_ne_zero) z
  have hdu : ∀ K, DifferentiableAt ℝ (PQForm.coeff u I₀ K) z := fun K =>
    (((contDiffOn_piLp (𝕜 := ℝ) 2).mp hu.contDiffOn (I₀, K)).differentiableOn one_ne_zero
      z (Set.mem_univ z)).differentiableAt Filter.univ_mem
  have hc_smul : ∀ K, PQForm.coeff (fun w => θ w • u w) I₀ K =
      fun w => θ w * PQForm.coeff u I₀ K w := fun _ => rfl
  simp only [C87.dbarCoord_coeff, hc_smul]
  have hsum : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      dzbar k.1 (fun w => θ w * PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2) w) z) =
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * (dzbar k.1 θ z *
        PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2) z)) +
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * (θ z *
        dzbar k.1 (PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2)) z)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dzbar_mul hdθ (hdu _)]
    ring
  rw [hsum, mul_add]
  have h1 : θ z * (koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2)) z) =
      koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * (θ z * dzbar k.1 (PQForm.coeff u I₀ (MultiIdx.erase J k.1 k.2)) z) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1, add_comm]
  congr 2
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem norm_add_sq_le_two_mul_sq {E : Type*} [NormedAddCommGroup E] (a b : E) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h1 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem sq_sum_le_card_mul_sum_sq_norm {ι : Type*} (t : Finset ι) (f : ι → ℂ) :
    ‖∑ i ∈ t, f i‖ ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, ‖f i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ t, f i‖ ^ 2 ≤ (∑ i ∈ t, ‖f i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le t f) 2
  exact h1.trans sq_sum_le_card_mul_sum_sq

/-- Localized Euclidean `L²` Friedrichs density theorem for `(p, s)`-forms on bounded smooth
domains `Ω ⊆ ℂⁿ`, approximating `φ` vanishing a.e. outside a compact subset `K ⊆ U` by smooth
compactly supported forms `φ_ν ∈ C_c^∞(U)`. -/
theorem w9Friedrichs_euclid {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : CConvexGromov.HasSmoothBoundary Ω) {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p s} {ψ : PQForm n p (s + 1)}
    (hφ_l2 : MemEuclidL2Form Ω φ) (hψ_l2 : MemEuclidL2Form Ω ψ)
    (hφ_dbar : Hormander.IsDistributionalDbar Ω φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p s,
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U) ∧
      Tendsto (fun ν => euclidL2NormSq Ω (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => euclidL2NormSq Ω (C87.dbarCoord (φ_ν ν) - ψ)) atTop (𝓝 0) := by
  obtain ⟨K, hK_comp, hK_sub, hφ_zero⟩ := hsupp
  obtain ⟨θ, hθ_cd, hθ_cs, hθ_ts, hθ_01, V, hV_open, hKV, hθ_one⟩ :=
    CConvexGromov.Paper.k35_urysohn hK_comp hU hK_sub
  let θc : Cn n → ℂ := fun z => (θ z : ℂ)
  have hθc_cd : ContDiff ℝ ∞ θc := Complex.ofRealCLM.contDiff.comp hθ_cd
  have hθc_cd1 : ContDiff ℝ 1 θc := hθc_cd.of_le (by simp)
  have hθc_norm : ∀ z, ‖θc z‖ ≤ 1 := fun z => by
    have h01 := hθ_01 z
    simpa [θc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h01.1] using h01.2
  have hφ_lp := (memEuclidL2Form_iff_memLp_coeff hΩ).mp hφ_l2
  have hψ_lp := (memEuclidL2Form_iff_memLp_coeff hΩ).mp hψ_l2
  have hweak := isWeakDbarOn_of_distributional hφ_lp hψ_lp hφ_dbar
  have hφ_coeff_zero : ∀ I₀ I, PQForm.coeff φ I₀ I =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0 := by
    intro I₀ I
    filter_upwards [hφ_zero] with z hz
    change FormFiber.coeff (φ z) I₀ I = 0
    rw [hz]
    rfl
  have hψ_coeff_zero : ∀ I₀ J, PQForm.coeff ψ I₀ J =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0 := by
    intro I₀ J
    have h0 := isWeakDbarOn_ae_eq_zero_sdiff hΩ hK_comp (hweak I₀) (hφ_coeff_zero I₀) J
    filter_upwards [h0] with z hz
    have hk2 := koszulSign_sq p
    have hz' : koszulSign p * PQForm.coeff ψ I₀ J z = 0 := hz
    calc PQForm.coeff ψ I₀ J z
        = (koszulSign p ^ 2) * PQForm.coeff ψ I₀ J z := by rw [hk2, one_mul]
      _ = koszulSign p * (koszulSign p * PQForm.coeff ψ I₀ J z) := by ring
      _ = koszulSign p * 0 := by rw [hz']
      _ = 0 := mul_zero _
  have hψ_zero : ψ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0 := by
    have hall : ∀ᵐ z ∂(MeasureTheory.volume.restrict (Ω \ K)),
        ∀ IJ : FormIdx n p (s + 1), PQForm.coeff ψ IJ.1 IJ.2 z = 0 :=
      ae_all_iff.mpr fun IJ => hψ_coeff_zero IJ.1 IJ.2
    filter_upwards [hall] with z hz
    exact FormFiber.ext fun I₀ J => hz (I₀, J)
  have hΩK_meas : MeasurableSet (Ω \ K) := hΩ.measurableSet.diff hK_comp.isClosed.measurableSet
  have hφ_ae_Ω : ∀ᵐ z ∂(MeasureTheory.volume.restrict Ω), z ∉ K → φ z = 0 := by
    have h1 : ∀ᵐ z ∂MeasureTheory.volume, z ∈ Ω \ K → φ z = 0 :=
      (ae_restrict_iff' hΩK_meas).mp hφ_zero
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ hzK
    exact hz ⟨hzΩ, hzK⟩
  have hψ_ae_Ω : ∀ᵐ z ∂(MeasureTheory.volume.restrict Ω), z ∉ K → ψ z = 0 := by
    have h1 : ∀ᵐ z ∂MeasureTheory.volume, z ∈ Ω \ K → ψ z = 0 :=
      (ae_restrict_iff' hΩK_meas).mp hψ_zero
    filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ hzK
    exact hz ⟨hzΩ, hzK⟩
  obtain ⟨u_m, hu_cd, hu_lim, hdu_lim⟩ := friedrichs_pqform hΩ hb hs hweak
  have hdu_lim' : Tendsto (fun m => ∫ z in Ω, ‖C87.dbarCoord (u_m m) z - ψ z‖ ^ 2)
      atTop (𝓝 0) := by
    have heq : ∀ m, C87.dbarCoord (u_m m) =
        PQForm.ofCoeff fun I₀ J z =>
          koszulSign p * CConvexGromov.classicalDbarCoeff (PQForm.coeff (u_m m) I₀) J z :=
      fun m => dbarCoord_eq_classicalDbarCoeff (u_m m)
    simpa only [heq] using hdu_lim
  let φ_ν : ℕ → PQForm n p s := fun ν z => θc z • u_m ν z
  refine ⟨φ_ν, fun ν => ?_, ?_, ?_⟩
  · refine ⟨hθc_cd.smul (hu_cd ν), ?_, ?_⟩
    · have hsub : Function.support (φ_ν ν) ⊆ tsupport θ := by
        intro z hz
        by_contra hnot
        have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply hz
        simp [φ_ν, θc, hθ0]
      exact hθ_cs.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal hsub (isClosed_tsupport θ))
    · have hsub : Function.support (φ_ν ν) ⊆ tsupport θ := by
        intro z hz
        by_contra hnot
        have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hnot
        apply hz
        simp [φ_ν, θc, hθ0]
      exact (closure_minimal hsub (isClosed_tsupport θ)).trans hθ_ts
  · have hφ_ν_l2 : ∀ ν, MemEuclidL2Form Ω (φ_ν ν) := fun ν =>
      memEuclidL2Form_of_continuous_bounded hΩ hb ((hθc_cd.smul (hu_cd ν)).continuous)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
      (fun ν => euclidL2NormSq_nonneg Ω _) (fun ν => ?_)
    have hdiff_l2 := memEuclidL2Form_sub hΩ (hφ_ν_l2 ν) hφ_l2
    have hu_diff_l2 := memEuclidL2Form_sub hΩ
      (memEuclidL2Form_of_continuous_bounded hΩ hb (hu_cd ν).continuous) hφ_l2
    refine setIntegral_mono_ae_restrict hdiff_l2.2 hu_diff_l2.2 ?_
    filter_upwards [hφ_ae_Ω] with z hz
    have heq_z : φ_ν ν z - φ z = θc z • (u_m ν z - φ z) := by
      by_cases hzK : z ∈ K
      · have h1 : θc z = 1 := by simp [θc, hθ_one z (hKV hzK)]
        simp [φ_ν, h1]
      · have h0 : φ z = 0 := hz hzK
        simp [φ_ν, h0]
    change ‖φ_ν ν z - φ z‖ ^ 2 ≤ ‖u_m ν z - φ z‖ ^ 2
    rw [heq_z, norm_smul, mul_pow]
    calc ‖θc z‖ ^ 2 * ‖u_m ν z - φ z‖ ^ 2
        ≤ 1 ^ 2 * ‖u_m ν z - φ z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hθc_norm z) 2)
            (sq_nonneg _)
      _ = ‖u_m ν z - φ z‖ ^ 2 := by ring
  · have hdz_zero_V : ∀ k : Fin n, ∀ z ∈ V, dzbar k θc z = 0 := by
      intro k z hzV
      have hev : θc =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
        filter_upwards [hV_open.mem_nhds hzV] with w hw
        simp [θc, hθ_one w hw]
      have hfd : fderiv ℝ θc z = 0 := by
        rw [hev.fderiv_eq]
        exact (hasFDerivAt_const (1 : ℂ) z).fderiv
      simp [dzbar, dzbarDir, hfd]
    have hdz_supp : ∀ k : Fin n, Function.support (dzbar k θc) ⊆ tsupport θ := by
      intro k z hz
      by_contra hnot
      have hev : θc =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport θ).isOpen_compl.mem_nhds hnot] with w hw
        simp [θc, image_eq_zero_of_notMem_tsupport hw]
      have hfd : fderiv ℝ θc z = 0 := by
        rw [hev.fderiv_eq]
        exact (hasFDerivAt_const (0 : ℂ) z).fderiv
      apply hz
      simp [dzbar, dzbarDir, hfd]
    have hdz_bound : ∀ k : Fin n, ∃ Mk : ℝ, 0 ≤ Mk ∧ ∀ z : Cn n, ‖dzbar k θc z‖ ≤ Mk := by
      intro k
      have hcont : Continuous (dzbar k θc) :=
        (contDiffOn_univ.mp (hθc_cd.contDiffOn.dzbar isOpen_univ k)).continuous
      by_cases hne : (tsupport θ).Nonempty
      · obtain ⟨zmax, _, hzmax⟩ :=
          hθ_cs.isCompact.exists_isMaxOn hne hcont.norm.continuousOn
        refine ⟨‖dzbar k θc zmax‖, norm_nonneg _, fun z => ?_⟩
        by_cases hz : z ∈ tsupport θ
        · exact hzmax hz
        · have h0 : dzbar k θc z = 0 :=
            notMem_support.mp fun hm => hz (hdz_supp k hm)
          rw [h0, norm_zero]
          exact norm_nonneg _
      · refine ⟨0, le_rfl, fun z => ?_⟩
        have hnot : z ∉ tsupport θ := fun hz => hne ⟨z, hz⟩
        have h0 : dzbar k θc z = 0 :=
          notMem_support.mp fun hm => hnot (hdz_supp k hm)
        rw [h0, norm_zero]
    choose Mk hMk_nn hMk_bd using hdz_bound
    let M : ℝ := 1 + ∑ k : Fin n, Mk k
    have hM_bd : ∀ (k : Fin n) (z : Cn n), ‖dzbar k θc z‖ ≤ M := fun k z =>
      (hMk_bd k z).trans (by
        have hle : Mk k ≤ ∑ j : Fin n, Mk j :=
          Finset.single_le_sum (fun j _ => hMk_nn j) (Finset.mem_univ k)
        dsimp [M]; linarith)
    let C_err : ℝ := (Fintype.card (FormIdx n p (s + 1)) : ℝ) * ((s + 1 : ℝ) ^ 2 * M ^ 2)
    have hC_err_nn : 0 ≤ C_err := by positivity
    have hlim_rhs : Tendsto (fun ν =>
        2 * (∫ z in Ω, ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2) +
          (2 * C_err) * (∫ z in Ω, ‖u_m ν z - φ z‖ ^ 2)) atTop (𝓝 0) := by
      simpa using (hdu_lim'.const_mul 2).add (hu_lim.const_mul (2 * C_err))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun ν => euclidL2NormSq_nonneg Ω _) (fun ν => ?_)
    have hdφ_cd : ContDiff ℝ ∞ (C87.dbarCoord (φ_ν ν)) :=
      contDiffOn_univ.mp (C87.contDiffOn_dbarCoord_top isOpen_univ (hθc_cd.smul (hu_cd ν)).contDiffOn)
    have hdφ_l2 : MemEuclidL2Form Ω (C87.dbarCoord (φ_ν ν)) :=
      memEuclidL2Form_of_continuous_bounded hΩ hb hdφ_cd.continuous
    have hdu_cd : ContDiff ℝ ∞ (C87.dbarCoord (u_m ν)) :=
      contDiffOn_univ.mp (C87.contDiffOn_dbarCoord_top isOpen_univ (hu_cd ν).contDiffOn)
    have hdu_l2 : MemEuclidL2Form Ω (C87.dbarCoord (u_m ν)) :=
      memEuclidL2Form_of_continuous_bounded hΩ hb hdu_cd.continuous
    have hlhs_int := (memEuclidL2Form_sub hΩ hdφ_l2 hψ_l2).2
    have hdu_diff_int : IntegrableOn (fun z => ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2)
        Ω MeasureTheory.volume := (memEuclidL2Form_sub hΩ hdu_l2 hψ_l2).2
    have hu_diff_int : IntegrableOn (fun z => ‖u_m ν z - φ z‖ ^ 2)
        Ω MeasureTheory.volume := (memEuclidL2Form_sub hΩ
      (memEuclidL2Form_of_continuous_bounded hΩ hb (hu_cd ν).continuous) hφ_l2).2
    have hrhs_int : IntegrableOn (fun z =>
        2 * ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2 + (2 * C_err) * ‖u_m ν z - φ z‖ ^ 2)
        Ω MeasureTheory.volume :=
      (hdu_diff_int.const_mul 2).add (hu_diff_int.const_mul (2 * C_err))
    have hmono : (∫ z in Ω, ‖C87.dbarCoord (φ_ν ν) z - ψ z‖ ^ 2) ≤
        ∫ z in Ω, (2 * ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2 +
          (2 * C_err) * ‖u_m ν z - φ z‖ ^ 2) := by
      refine setIntegral_mono_ae_restrict hlhs_int hrhs_int ?_
      filter_upwards [hφ_ae_Ω, hψ_ae_Ω] with z hzφ hzψ
      let errTerm : FormFiber n p (s + 1) := FormFiber.ofCoeff fun I₀ J =>
        koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 θc z *
            PQForm.coeff (u_m ν) I₀ (MultiIdx.erase J k.1 k.2) z
      have hsplit : C87.dbarCoord (φ_ν ν) z - ψ z =
          (θc z • (C87.dbarCoord (u_m ν) z - ψ z)) + errTerm := by
        apply FormFiber.ext
        intro I₀ J
        dsimp only [errTerm]
        rw [FormFiber.coeff_add, FormFiber.coeff_sub, FormFiber.coeff_smul, FormFiber.coeff_sub,
          FormFiber.coeff_ofCoeff]
        change PQForm.coeff (C87.dbarCoord (fun w => θc w • u_m ν w)) I₀ J z -
            PQForm.coeff ψ I₀ J z =
          θc z * (PQForm.coeff (C87.dbarCoord (u_m ν)) I₀ J z - PQForm.coeff ψ I₀ J z) +
            koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 θc z *
                PQForm.coeff (u_m ν) I₀ (MultiIdx.erase J k.1 k.2) z
        rw [dbarCoord_smul hθc_cd1 ((hu_cd ν).of_le (by simp)) I₀ J z]
        have hψ_term : θc z * PQForm.coeff ψ I₀ J z = PQForm.coeff ψ I₀ J z := by
          by_cases hzK : z ∈ K
          · simp [θc, hθ_one z (hKV hzK)]
          · have h0 : PQForm.coeff ψ I₀ J z = 0 := by
              change FormFiber.coeff (ψ z) I₀ J = 0
              rw [hzψ hzK]
              rfl
            rw [h0, mul_zero]
        linear_combination hψ_term
      have h1 : ‖θc z • (C87.dbarCoord (u_m ν) z - ψ z)‖ ^ 2 ≤
          ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2 := by
        rw [norm_smul, mul_pow]
        calc ‖θc z‖ ^ 2 * ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2
            ≤ 1 ^ 2 * ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hθc_norm z) 2)
                (sq_nonneg _)
          _ = ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2 := by ring
      have h2 : ‖errTerm‖ ^ 2 ≤ C_err * ‖u_m ν z - φ z‖ ^ 2 := by
        rw [FormFiber.norm_sq_eq,
          ← Fintype.sum_prod_type' (fun I₀ J => ‖FormFiber.coeff errTerm I₀ J‖ ^ 2)]
        have hterm : ∀ IJ : FormIdx n p (s + 1),
            ‖FormFiber.coeff errTerm IJ.1 IJ.2‖ ^ 2 ≤
              ((s + 1 : ℝ) ^ 2 * M ^ 2) * ‖u_m ν z - φ z‖ ^ 2 := by
          rintro ⟨I₀, J⟩
          rw [FormFiber.coeff_ofCoeff, norm_mul, norm_koszulSign, one_mul]
          have heq_diff : (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * dzbar k.1 θc z *
                PQForm.coeff (u_m ν) I₀ (MultiIdx.erase J k.1 k.2) z) =
              ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * dzbar k.1 θc z *
                PQForm.coeff (u_m ν - φ) I₀ (MultiIdx.erase J k.1 k.2) z := by
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hzK : z ∈ K
            · rw [hdz_zero_V k.1 z (hKV hzK)]
              simp
            · have h0 : FormFiber.coeff (φ z) I₀ (MultiIdx.erase J k.1 k.2) = 0 := by
                rw [hzφ hzK]
                rfl
              change wedgeSign J.1 k.1 * dzbar k.1 θc z *
                  FormFiber.coeff (u_m ν z) I₀ (MultiIdx.erase J k.1 k.2) =
                wedgeSign J.1 k.1 * dzbar k.1 θc z *
                  (FormFiber.coeff (u_m ν z) I₀ (MultiIdx.erase J k.1 k.2) -
                    FormFiber.coeff (φ z) I₀ (MultiIdx.erase J k.1 k.2))
              rw [h0, sub_zero]
          rw [heq_diff]
          have hcs := sq_sum_le_card_mul_sum_sq_norm J.1.attach fun k =>
            wedgeSign J.1 k.1 * dzbar k.1 θc z *
              PQForm.coeff (u_m ν - φ) I₀ (MultiIdx.erase J k.1 k.2) z
          have hcard : (J.1.attach.card : ℝ) = (s + 1 : ℝ) := by
            rw [Finset.card_attach, J.2]; push_cast; rfl
          rw [hcard] at hcs
          have hsum_k : (∑ k ∈ J.1.attach, ‖wedgeSign J.1 k.1 * dzbar k.1 θc z *
                PQForm.coeff (u_m ν - φ) I₀ (MultiIdx.erase J k.1 k.2) z‖ ^ 2) ≤
              (s + 1 : ℝ) * (M ^ 2 * ‖u_m ν z - φ z‖ ^ 2) := by
            calc (∑ k ∈ J.1.attach, ‖wedgeSign J.1 k.1 * dzbar k.1 θc z *
                    PQForm.coeff (u_m ν - φ) I₀ (MultiIdx.erase J k.1 k.2) z‖ ^ 2)
                ≤ ∑ _k ∈ J.1.attach, (M ^ 2 * ‖u_m ν z - φ z‖ ^ 2) := by
                  refine Finset.sum_le_sum fun k _ => ?_
                  have hws : ‖wedgeSign J.1 k.1‖ = 1 := norm_wedgeSign J.1 k.1
                  rw [norm_mul, norm_mul, hws, one_mul, mul_pow]
                  have hc_le : ‖PQForm.coeff (u_m ν - φ) I₀ (MultiIdx.erase J k.1 k.2) z‖ ^ 2 ≤
                      ‖u_m ν z - φ z‖ ^ 2 := by
                    change ‖FormFiber.coeff (u_m ν z - φ z) I₀ (MultiIdx.erase J k.1 k.2)‖ ^ 2 ≤
                      ‖u_m ν z - φ z‖ ^ 2
                    rw [FormFiber.norm_sq_eq,
                      ← Fintype.sum_prod_type' (fun A B =>
                        ‖FormFiber.coeff (u_m ν z - φ z) A B‖ ^ 2)]
                    exact Finset.single_le_sum
                      (f := fun AB : FormIdx n p s =>
                        ‖FormFiber.coeff (u_m ν z - φ z) AB.1 AB.2‖ ^ 2)
                      (fun _ _ => sq_nonneg _)
                      (Finset.mem_univ (I₀, MultiIdx.erase J k.1 k.2))
                  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hM_bd k.1 z) 2)
                    hc_le (sq_nonneg _) (sq_nonneg M)
              _ = (J.1.attach.card : ℝ) * (M ^ 2 * ‖u_m ν z - φ z‖ ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ = (s + 1 : ℝ) * (M ^ 2 * ‖u_m ν z - φ z‖ ^ 2) := by rw [hcard]
          calc ‖∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * dzbar k.1 θc z *
                  PQForm.coeff (u_m ν - φ) I₀ (MultiIdx.erase J k.1 k.2) z‖ ^ 2
              ≤ (s + 1 : ℝ) * ∑ k ∈ J.1.attach, ‖wedgeSign J.1 k.1 * dzbar k.1 θc z *
                  PQForm.coeff (u_m ν - φ) I₀ (MultiIdx.erase J k.1 k.2) z‖ ^ 2 := hcs
            _ ≤ (s + 1 : ℝ) * ((s + 1 : ℝ) * (M ^ 2 * ‖u_m ν z - φ z‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left hsum_k (by positivity)
            _ = ((s + 1 : ℝ) ^ 2 * M ^ 2) * ‖u_m ν z - φ z‖ ^ 2 := by ring
        calc (∑ IJ : FormIdx n p (s + 1), ‖FormFiber.coeff errTerm IJ.1 IJ.2‖ ^ 2)
            ≤ ∑ _IJ : FormIdx n p (s + 1), ((s + 1 : ℝ) ^ 2 * M ^ 2) * ‖u_m ν z - φ z‖ ^ 2 :=
              Finset.sum_le_sum fun IJ _ => hterm IJ
          _ = (Fintype.card (FormIdx n p (s + 1)) : ℝ) *
                (((s + 1 : ℝ) ^ 2 * M ^ 2) * ‖u_m ν z - φ z‖ ^ 2) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ = C_err * ‖u_m ν z - φ z‖ ^ 2 := by dsimp [C_err]; ring
      calc ‖C87.dbarCoord (φ_ν ν) z - ψ z‖ ^ 2
          = ‖(θc z • (C87.dbarCoord (u_m ν) z - ψ z)) + errTerm‖ ^ 2 := by rw [hsplit]
        _ ≤ 2 * ‖θc z • (C87.dbarCoord (u_m ν) z - ψ z)‖ ^ 2 + 2 * ‖errTerm‖ ^ 2 :=
            norm_add_sq_le_two_mul_sq _ _
        _ ≤ 2 * ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2 + 2 * (C_err * ‖u_m ν z - φ z‖ ^ 2) :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num))
              (mul_le_mul_of_nonneg_left h2 (by norm_num))
        _ = 2 * ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2 + (2 * C_err) * ‖u_m ν z - φ z‖ ^ 2 := by
            ring
    calc euclidL2NormSq Ω (C87.dbarCoord (φ_ν ν) - ψ)
        ≤ ∫ z in Ω, (2 * ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2 +
            (2 * C_err) * ‖u_m ν z - φ z‖ ^ 2) := hmono
      _ = 2 * (∫ z in Ω, ‖C87.dbarCoord (u_m ν) z - ψ z‖ ^ 2) +
            (2 * C_err) * (∫ z in Ω, ‖u_m ν z - φ z‖ ^ 2) := by
          rw [integral_add (hdu_diff_int.const_mul 2) (hu_diff_int.const_mul (2 * C_err)),
            integral_const_mul, integral_const_mul]

private theorem euclidL2NormSq_eq_zero_of_isDistributionalDbarPred_zero
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {v : PQForm n p (0 - 1)} {g : PQForm n p 0}
    (hg_l2 : MemEuclidL2Form Ω g)
    (hdbar : Hormander.IsDistributionalDbarPred (q := 0) Ω v g) :
    euclidL2NormSq Ω (0 - g) = 0 := by
  have hg_lp := (memEuclidL2Form_iff_memLp_coeff hΩ).mp hg_l2
  have hzero : ∀ I₀ : MultiIdx n p, ∀ J : MultiIdx n 0,
      PQForm.coeff g I₀ J =ᵐ[MeasureTheory.volume.restrict Ω] 0 := by
    intro I₀ J
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    have hloc : LocallyIntegrableOn (PQForm.coeff g I₀ default) Ω MeasureTheory.volume :=
      locallyIntegrableOn_of_locallyIntegrable_restrict
        (((memLp_indicator_iff_restrict hΩ.measurableSet).mp (hg_lp I₀ default)).locallyIntegrable
          one_le_two)
    have hae : ∀ᵐ z ∂MeasureTheory.volume, z ∈ Ω → PQForm.coeff g I₀ default z = 0 := by
      refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun χ hχ hχc hχsub => ?_
      have htest : CConvexGromov.IsTestFn Ω (fun x => (χ x : ℂ)) := by
        refine ⟨Complex.ofRealCLM.contDiff.comp (hχ.of_le (by simp)), ?_, ?_⟩
        · exact hχc.comp_left Complex.ofReal_zero
        · refine (closure_minimal ?_ (isClosed_tsupport _)).trans hχsub
          intro x hx
          exact subset_tsupport _ (by simpa using hx)
      have hweak := hdbar I₀ default (fun x => (χ x : ℂ)) htest
      have hJ_empty : (default : MultiIdx n 0).1 = ∅ :=
        Finset.card_eq_zero.mp (default : MultiIdx n 0).2
      have hrhs0 : (∑ k ∈ (default : MultiIdx n 0).1.attach,
          wedgeSign (default : MultiIdx n 0).1 k.1 *
            ∫ z in Ω, PQForm.coeff v I₀ (MultiIdx.erasePred default k.1 k.2) z *
              dzbar k.1 (fun x => (χ x : ℂ)) z) = 0 :=
        Finset.sum_eq_zero fun k _ =>
          False.elim (Finset.notMem_empty k.1
            ((congrArg (fun s : Finset (Fin n) => k.1 ∈ s) hJ_empty).mp k.2))
      rw [hrhs0, mul_zero, neg_zero] at hweak
      have hlhs_eq : (∫ x, χ x • PQForm.coeff g I₀ default x) =
          ∫ z in Ω, PQForm.coeff g I₀ default z * (χ z : ℂ) := by
        rw [← integral_indicator hΩ.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        by_cases hz : z ∈ Ω
        · simp [hz, Complex.real_smul, mul_comm]
        · have hz_not : z ∉ tsupport χ := fun hm => hz (hχsub hm)
          have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hz_not
          simp [hz, hχ0]
      rw [hlhs_eq, hweak]
    exact (ae_restrict_iff' hΩ.measurableSet).mpr hae
  have hgae : (0 - g) =ᵐ[MeasureTheory.volume.restrict Ω] 0 := by
    have hall : ∀ᵐ z ∂(MeasureTheory.volume.restrict Ω),
        ∀ IJ : FormIdx n p 0, PQForm.coeff g IJ.1 IJ.2 z = 0 :=
      ae_all_iff.mpr fun IJ => hzero IJ.1 IJ.2
    filter_upwards [hall] with z hz
    change (0 : FormFiber n p 0) - g z = 0
    rw [zero_sub, neg_eq_zero]
    exact FormFiber.ext fun I₀ J => hz (I₀, J)
  unfold euclidL2NormSq
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hgae] with z hz
  rw [hz]
  simp

/-- Shifted-degree `(p, q - 1) → (p, q)` localized Euclidean `L²` Friedrichs density theorem,
covering `q = 0` as well as `q = r + 1`. -/
theorem w9Friedrichs_euclid_pred {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : CConvexGromov.HasSmoothBoundary Ω) {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p (q - 1)} {ψ : PQForm n p q}
    (hφ_l2 : MemEuclidL2Form Ω φ) (hψ_l2 : MemEuclidL2Form Ω ψ)
    (hφ_dbar : Hormander.IsDistributionalDbarPred Ω φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p (q - 1),
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U) ∧
      Tendsto (fun ν => euclidL2NormSq Ω (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => euclidL2NormSq Ω (C87.dbarCoordPred (φ_ν ν) - ψ)) atTop (𝓝 0) := by
  cases q with
  | zero =>
    obtain ⟨K, hK_comp, hK_sub, hφ_zero⟩ := hsupp
    obtain ⟨θ, hθ_cd, hθ_cs, hθ_ts, hθ_01, V, _, hKV, hθ_one⟩ :=
      CConvexGromov.Paper.k35_urysohn hK_comp hU hK_sub
    let θc : Cn n → ℂ := fun z => (θ z : ℂ)
    have hθc_cd : ContDiff ℝ ∞ θc := Complex.ofRealCLM.contDiff.comp hθ_cd
    have hθc_norm : ∀ z, ‖θc z‖ ≤ 1 := fun z => by
      have h01 := hθ_01 z
      simpa [θc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h01.1] using h01.2
    have hΩK_meas : MeasurableSet (Ω \ K) := hΩ.measurableSet.diff hK_comp.isClosed.measurableSet
    have hφ_ae_Ω : ∀ᵐ z ∂(MeasureTheory.volume.restrict Ω), z ∉ K → φ z = 0 := by
      have h1 : ∀ᵐ z ∂MeasureTheory.volume, z ∈ Ω \ K → φ z = 0 :=
        (ae_restrict_iff' hΩK_meas).mp hφ_zero
      filter_upwards [ae_restrict_of_ae h1, ae_restrict_mem hΩ.measurableSet] with z hz hzΩ hzK
      exact hz ⟨hzΩ, hzK⟩
    have hφ_lp := (memEuclidL2Form_iff_memLp_coeff hΩ).mp hφ_l2
    obtain ⟨u_m, hu_cd, hu_lim⟩ := memLp_pqform_smooth_approx hΩ hφ_lp
    let φ_ν : ℕ → PQForm n p (0 - 1) := fun ν z => θc z • u_m ν z
    refine ⟨φ_ν, fun ν => ?_, ?_, ?_⟩
    · refine ⟨hθc_cd.smul (hu_cd ν), ?_, ?_⟩
      · have hsub : Function.support (φ_ν ν) ⊆ tsupport θ := by
          intro z hz
          by_contra hnot
          have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hnot
          apply hz
          simp [φ_ν, θc, hθ0]
        exact hθ_cs.isCompact.of_isClosed_subset (isClosed_tsupport _)
          (closure_minimal hsub (isClosed_tsupport θ))
      · have hsub : Function.support (φ_ν ν) ⊆ tsupport θ := by
          intro z hz
          by_contra hnot
          have hθ0 : θ z = 0 := image_eq_zero_of_notMem_tsupport hnot
          apply hz
          simp [φ_ν, θc, hθ0]
        exact (closure_minimal hsub (isClosed_tsupport θ)).trans hθ_ts
    · have hφ_ν_l2 : ∀ ν, MemEuclidL2Form Ω (φ_ν ν) := fun ν =>
        memEuclidL2Form_of_continuous_bounded hΩ hb ((hθc_cd.smul (hu_cd ν)).continuous)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu_lim
        (fun ν => euclidL2NormSq_nonneg Ω _) (fun ν => ?_)
      have hdiff_l2 := memEuclidL2Form_sub hΩ (hφ_ν_l2 ν) hφ_l2
      have hu_diff_l2 := memEuclidL2Form_sub hΩ
        (memEuclidL2Form_of_continuous_bounded hΩ hb (hu_cd ν).continuous) hφ_l2
      refine setIntegral_mono_ae_restrict hdiff_l2.2 hu_diff_l2.2 ?_
      filter_upwards [hφ_ae_Ω] with z hz
      have heq_z : φ_ν ν z - φ z = θc z • (u_m ν z - φ z) := by
        by_cases hzK : z ∈ K
        · have h1 : θc z = 1 := by simp [θc, hθ_one z (hKV hzK)]
          simp [φ_ν, h1]
        · have h0 : φ z = 0 := hz hzK
          simp [φ_ν, h0]
      change ‖φ_ν ν z - φ z‖ ^ 2 ≤ ‖u_m ν z - φ z‖ ^ 2
      rw [heq_z, norm_smul, mul_pow]
      calc ‖θc z‖ ^ 2 * ‖u_m ν z - φ z‖ ^ 2
          ≤ 1 ^ 2 * ‖u_m ν z - φ z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hθc_norm z) 2)
              (sq_nonneg _)
        _ = ‖u_m ν z - φ z‖ ^ 2 := by ring
    · have h0 : euclidL2NormSq Ω (0 - ψ) = 0 :=
        euclidL2NormSq_eq_zero_of_isDistributionalDbarPred_zero hΩ hψ_l2 hφ_dbar
      have heq : (fun ν => euclidL2NormSq Ω (C87.dbarCoordPred (φ_ν ν) - ψ)) = fun _ => 0 := by
        funext ν
        rw [C87.dbarCoordPred_zero_deg, h0]
      rw [heq]
      exact tendsto_const_nhds
  | succ r =>
    exact w9Friedrichs_euclid hΩ hb hs hU hφ_l2 hψ_l2 hφ_dbar hsupp

/-- Localized metric `L²(Ω, κ dλ)` Friedrichs density theorem for general positive density `κ`. -/
theorem w9Friedrichs_of_density {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : CConvexGromov.HasSmoothBoundary Ω) {Nhd : Set (Cn n)} (hNhd : IsOpen Nhd)
    (hcl : closure Ω ⊆ Nhd) {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ (closure Ω))
    (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z) {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p s} {ψ : PQForm n p (s + 1)}
    (hφ_l2 : MemMetricL2Form Ω G κ φ) (hψ_l2 : MemMetricL2Form Ω G κ ψ)
    (hφ_dbar : Hormander.IsDistributionalDbar Ω φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p s,
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U) ∧
      Tendsto (fun ν => metricL2NormSq Ω G κ (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => metricL2NormSq Ω G κ (C87.dbarCoord (φ_ν ν) - ψ)) atTop (𝓝 0) := by
  have hφ_e := (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mp
    hφ_l2
  have hψ_e := (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mp
    hψ_l2
  obtain ⟨φ_ν, hφ_ν_supp, hlim1, hlim2⟩ :=
    w9Friedrichs_euclid hΩ hb hs hU hφ_e hψ_e hφ_dbar hsupp
  obtain ⟨_, c₂v, _, _, hbdv⟩ :=
    exists_metricL2NormSq_bounds hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos p s
  obtain ⟨_, c₂d, _, _, hbdd⟩ :=
    exists_metricL2NormSq_bounds hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos p (s + 1)
  refine ⟨φ_ν, hφ_ν_supp, ?_, ?_⟩
  · have hdiff_m : ∀ ν, MemMetricL2Form Ω G κ (φ_ν ν - φ) := fun ν =>
      (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mpr
        (memEuclidL2Form_sub hΩ
          (memEuclidL2Form_of_continuous_bounded hΩ hb (hφ_ν_supp ν).1.continuous) hφ_e)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim1.const_mul c₂v)
      (fun ν => metricL2NormSq_nonneg hΩ hcl G hG_pos κ _)
      (fun ν => (hbdv (φ_ν ν - φ) (hdiff_m ν)).2)
  · have hdiff_m : ∀ ν, MemMetricL2Form Ω G κ (C87.dbarCoord (φ_ν ν) - ψ) := fun ν =>
      (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mpr
        (memEuclidL2Form_sub hΩ
          (memEuclidL2Form_of_continuous_bounded hΩ hb
            (contDiffOn_univ.mp (C87.contDiffOn_dbarCoord_top isOpen_univ
              (hφ_ν_supp ν).1.contDiffOn)).continuous) hψ_e)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim2.const_mul c₂d)
      (fun ν => metricL2NormSq_nonneg hΩ hcl G hG_pos κ _)
      (fun ν => (hbdd (C87.dbarCoord (φ_ν ν) - ψ) (hdiff_m ν)).2)

/-- Shifted-degree `(p, q - 1) → (p, q)` localized metric `L²(Ω, κ dλ)` Friedrichs density
theorem for general positive density `κ`. -/
theorem w9Friedrichs_of_density_pred {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hs : CConvexGromov.HasSmoothBoundary Ω) {Nhd : Set (Cn n)} (hNhd : IsOpen Nhd)
    (hcl : closure Ω ⊆ Nhd) {G : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hG_smooth : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => G z j k) Nhd)
    (hG_pos : ∀ z ∈ Nhd, (G z).PosDef) {κ : Cn n → ℝ} (hκ_cont : ContinuousOn κ (closure Ω))
    (hκ_pos : ∀ z ∈ closure Ω, 0 < κ z) {U : Set (Cn n)} (hU : IsOpen U)
    {φ : PQForm n p (q - 1)} {ψ : PQForm n p q}
    (hφ_l2 : MemMetricL2Form Ω G κ φ) (hψ_l2 : MemMetricL2Form Ω G κ ψ)
    (hφ_dbar : Hormander.IsDistributionalDbarPred Ω φ ψ)
    (hsupp : ∃ K : Set (Cn n), IsCompact K ∧ K ⊆ U ∧
      φ =ᵐ[MeasureTheory.volume.restrict (Ω \ K)] 0) :
    ∃ φ_ν : ℕ → PQForm n p (q - 1),
      (∀ ν, ContDiff ℝ ∞ (φ_ν ν) ∧ HasCompactSupport (φ_ν ν) ∧ tsupport (φ_ν ν) ⊆ U) ∧
      Tendsto (fun ν => metricL2NormSq Ω G κ (φ_ν ν - φ)) atTop (𝓝 0) ∧
      Tendsto (fun ν => metricL2NormSq Ω G κ (C87.dbarCoordPred (φ_ν ν) - ψ)) atTop (𝓝 0) := by
  have hφ_e := (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mp
    hφ_l2
  have hψ_e := (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mp
    hψ_l2
  obtain ⟨φ_ν, hφ_ν_supp, hlim1, hlim2⟩ :=
    w9Friedrichs_euclid_pred hΩ hb hs hU hφ_e hψ_e hφ_dbar hsupp
  obtain ⟨_, c₂v, _, _, hbdv⟩ :=
    exists_metricL2NormSq_bounds hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos p (q - 1)
  obtain ⟨_, c₂d, _, _, hbdd⟩ :=
    exists_metricL2NormSq_bounds hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos p q
  refine ⟨φ_ν, hφ_ν_supp, ?_, ?_⟩
  · have hdiff_m : ∀ ν, MemMetricL2Form Ω G κ (φ_ν ν - φ) := fun ν =>
      (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mpr
        (memEuclidL2Form_sub hΩ
          (memEuclidL2Form_of_continuous_bounded hΩ hb (hφ_ν_supp ν).1.continuous) hφ_e)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim1.const_mul c₂v)
      (fun ν => metricL2NormSq_nonneg hΩ hcl G hG_pos κ _)
      (fun ν => (hbdv (φ_ν ν - φ) (hdiff_m ν)).2)
  · have hdφ_cont : ∀ ν, Continuous (C87.dbarCoordPred (φ_ν ν)) := fun ν => by
      cases q with
      | zero =>
        rw [C87.dbarCoordPred_zero_deg]
        exact continuous_zero
      | succ r =>
        exact (contDiffOn_univ.mp (C87.contDiffOn_dbarCoord_top isOpen_univ
          (hφ_ν_supp ν).1.contDiffOn)).continuous
    have hdiff_m : ∀ ν, MemMetricL2Form Ω G κ (C87.dbarCoordPred (φ_ν ν) - ψ) := fun ν =>
      (memMetricL2Form_iff_memEuclidL2Form hΩ hb hNhd hcl hG_smooth hG_pos hκ_cont hκ_pos).mpr
        (memEuclidL2Form_sub hΩ (memEuclidL2Form_of_continuous_bounded hΩ hb (hdφ_cont ν)) hψ_e)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim2.const_mul c₂d)
      (fun ν => metricL2NormSq_nonneg hΩ hcl G hG_pos κ _)
      (fun ν => (hbdd (C87.dbarCoordPred (φ_ν ν) - ψ) (hdiff_m ν)).2)

end LocalizedFriedrichs

/-! ## Section 3: Adapters for `Catlin.C83.W9.Setting` and `c83:aux:W9-dom` -/

section W9SettingAdapters

variable {n p q : ℕ}

/-- A global `ContDiff ℝ ∞` form is `C83.W9.SmoothUpToBoundaryW9 Ω U`. -/
theorem smoothUpToBoundaryW9_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω U : Set (Cn n)} (hΩ : IsOpen Ω) (hU : IsOpen U) {f : Cn n → F} (hf : ContDiff ℝ ∞ f) :
    C83.W9.SmoothUpToBoundaryW9 Ω U f :=
  C83.W9.SmoothUpToBoundaryW9.of_c87 hΩ hU (C87.SmoothUpToBoundary.of_contDiff Ω U hf)

/-- A global `ContDiff ℝ ∞` form is `C83.W9.SmoothOnClosureW9 Ω`. -/
theorem smoothOnClosureW9_of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {f : Cn n → F} (hf : ContDiff ℝ ∞ f) :
    C83.W9.SmoothOnClosureW9 Ω f :=
  C83.W9.SmoothOnClosureW9.of_c87 hΩ (C87.SmoothOnClosure.of_contDiff Ω hf)

/-- A compactly supported function with `tsupport f ⊆ U` satisfies
`C83.W9.VanishesOutsideCompactInClosure Ω U f`. -/
theorem vanishesOutsideCompactInClosure_of_hasCompactSupport {F : Type*} [Zero F]
    (Ω U : Set (Cn n)) {f : Cn n → F} (hc : HasCompactSupport f) (hts : tsupport f ⊆ U) :
    C83.W9.VanishesOutsideCompactInClosure Ω U f := by
  refine ⟨tsupport f ∩ closure Ω, hc.isCompact.inter_right isClosed_closure,
    Set.inter_subset_inter_left (closure Ω) hts, fun z hzcl hnot => ?_⟩
  have hz_not : z ∉ tsupport f := fun hm => hnot ⟨hm, hzcl⟩
  exact image_eq_zero_of_notMem_tsupport hz_not

/-- On `S : C83.W9.Setting n`, a global `ContDiff ℝ ∞` form satisfies `S.dbar φ = C87.dbarCoord φ`
everywhere on `ℂⁿ`. -/
theorem setting_dbar_eq_dbarCoord_of_contDiff (S : C83.W9.Setting n) {φ : PQForm n p q}
    (hφ : ContDiff ℝ ∞ φ) : S.dbar φ = C87.dbarCoord φ := by
  apply PQForm.ext
  intro I J
  funext z
  have hc : ∀ K, ContDiffOn ℝ 1 (PQForm.coeff φ I K) Set.univ := fun K =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hφ.contDiffOn (I, K)).of_le (by simp)
  change koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * C83.W9.dzbarLim S.Ω k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z =
    koszulSign p * ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff φ I (MultiIdx.erase J k.1 k.2)) z
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [C83.W9.dzbarLim_eq_of_contDiffOn S.isOpen_Ω isOpen_univ (hc _) k.1 trivial]

/-- On `S : C83.W9.Setting n`, a global `ContDiff ℝ ∞` form satisfies
`S.dbarPred φ = C87.dbarCoordPred φ` everywhere on `ℂⁿ`. -/
theorem setting_dbarPred_eq_dbarCoordPred_of_contDiff (S : C83.W9.Setting n)
    {φ : PQForm n p (q - 1)} (hφ : ContDiff ℝ ∞ φ) :
    S.dbarPred φ = C87.dbarCoordPred φ := by
  cases q with
  | zero => rw [C83.W9.Setting.dbarPred_zero_deg, C87.dbarCoordPred_zero_deg]
  | succ r => exact setting_dbar_eq_dbarCoord_of_contDiff S hφ

theorem setting_memL2Form_iff_memMetricL2Form (S : C83.W9.Setting n) (u : PQForm n p q) :
    C83.W9.MemL2Form S u ↔ MemMetricL2Form S.Ω S.G (w9Density n S.G) u := Iff.rfl

theorem setting_l2NormSq_eq_metricL2NormSq (S : C83.W9.Setting n) (u : PQForm n p q) :
    S.l2NormSq u = metricL2NormSq S.Ω S.G (w9Density n S.G) u := rfl

theorem setting_ae_volume_of_ae_dVg (S : C83.W9.Setting n)
    {K : Set (Cn n)} (hK : IsCompact K) {φ : PQForm n p q}
    (h : φ =ᵐ[S.dVg.restrict (S.Ω \ K)] 0) :
    φ =ᵐ[MeasureTheory.volume.restrict (S.Ω \ K)] 0 := by
  have hΩK : IsOpen (S.Ω \ K) := S.isOpen_Ω.sdiff hK.isClosed
  have hκ_cont : ContinuousOn (w9Density n S.G) (closure (S.Ω \ K)) :=
    ((contDiffOn_w9Density S.isOpen_Nhd S.smooth_G S.posDef_G).mono
      ((closure_mono Set.sdiff_subset).trans S.closure_sub_Nhd)).continuousOn
  have hκ_pos : ∀ z ∈ closure (S.Ω \ K), 0 < w9Density n S.G z := fun z hz =>
    w9Density_pos S.posDef_G (S.closure_sub_Nhd (closure_mono Set.sdiff_subset hz))
  have hac := volume_restrict_ac_metricMeasure hΩK hκ_cont hκ_pos
  exact hac.ae_eq h

/-- `C83.W9.Setting` equivalence between `C83.W9.MemL2Form S u` and `MemEuclidL2Form S.Ω u`. -/
theorem setting_memL2Form_iff_memEuclidL2Form (S : C83.W9.Setting n) (u : PQForm n p q) :
    C83.W9.MemL2Form S u ↔ MemEuclidL2Form S.Ω u :=
  memMetricL2Form_iff_memEuclidL2Form S.isOpen_Ω S.isBounded_Ω S.isOpen_Nhd S.closure_sub_Nhd
    S.smooth_G S.posDef_G S.continuousOn_kappa_closure
    (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))

theorem setting_memL2Form_add {S : C83.W9.Setting n} {u v : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    C83.W9.MemL2Form S (u + v) := by
  rw [setting_memL2Form_iff_memEuclidL2Form S, memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω] at hu hv ⊢
  intro I₀ I
  have heq : S.Ω.indicator (PQForm.coeff (u + v) I₀ I) =
      S.Ω.indicator (PQForm.coeff u I₀ I) + S.Ω.indicator (PQForm.coeff v I₀ I) := by
    funext z; by_cases hz : z ∈ S.Ω <;> simp [hz, PQForm.coeff]
  rw [heq]
  exact (hu I₀ I).add (hv I₀ I)

theorem setting_memL2Form_sub {S : C83.W9.Setting n} {u v : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    C83.W9.MemL2Form S (u - v) := by
  rw [setting_memL2Form_iff_memEuclidL2Form S, memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω] at hu hv ⊢
  intro I₀ I
  have heq : S.Ω.indicator (PQForm.coeff (u - v) I₀ I) =
      S.Ω.indicator (PQForm.coeff u I₀ I) - S.Ω.indicator (PQForm.coeff v I₀ I) := by
    funext z; by_cases hz : z ∈ S.Ω <;> simp [hz, PQForm.coeff]
  rw [heq]
  exact (hu I₀ I).sub (hv I₀ I)

theorem setting_memL2Form_neg {S : C83.W9.Setting n} {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) : C83.W9.MemL2Form S (-u) := by
  have h := setting_memL2Form_sub (C83.W9.MemL2Form.zero S) hu
  simpa using h

theorem setting_memL2Form_smul {S : C83.W9.Setting n} (c : ℂ) {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) : C83.W9.MemL2Form S (c • u) := by
  rw [setting_memL2Form_iff_memEuclidL2Form S, memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω] at hu ⊢
  intro I₀ I
  have heq : S.Ω.indicator (PQForm.coeff (c • u) I₀ I) =
      c • S.Ω.indicator (PQForm.coeff u I₀ I) := by
    funext z; by_cases hz : z ∈ S.Ω <;> simp [hz, PQForm.coeff]
  rw [heq]
  exact (hu I₀ I).const_smul c

theorem setting_memL2Form_of_continuousOn_closure {S : C83.W9.Setting n} {u : PQForm n p q}
    (hu : ContinuousOn u (closure S.Ω)) : C83.W9.MemL2Form S u :=
  (setting_memL2Form_iff_memEuclidL2Form S u).mpr
    (memEuclidL2Form_of_continuousOn_closure S.isOpen_Ω S.isBounded_Ω hu)

theorem setting_memL2Form_of_continuous {S : C83.W9.Setting n} {u : PQForm n p q}
    (hu : Continuous u) : C83.W9.MemL2Form S u :=
  setting_memL2Form_of_continuousOn_closure hu.continuousOn

private theorem fiberMetricInner_add_right {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (f h₁ h₂ : FormFiber n p q) :
    C87.fiberMetricInner G f (h₁ + h₂) =
      C87.fiberMetricInner G f h₁ + C87.fiberMetricInner G f h₂ := by
  rw [C87.fiberMetricInner_symm hG (h₁ + h₂) f, C87.fiberMetricInner_add_left, map_add,
    ← C87.fiberMetricInner_symm hG h₁ f, ← C87.fiberMetricInner_symm hG h₂ f]

private theorem fiberMetricInner_sub_left (G : Matrix (Fin n) (Fin n) ℂ)
    (f₁ f₂ h : FormFiber n p q) :
    C87.fiberMetricInner G (f₁ - f₂) h =
      C87.fiberMetricInner G f₁ h - C87.fiberMetricInner G f₂ h := by
  rw [sub_eq_add_neg, C87.fiberMetricInner_add_left, ← neg_one_smul ℂ f₂,
    C87.fiberMetricInner_smul_left]
  ring

private theorem fiberMetricInner_sub_right {G : Matrix (Fin n) (Fin n) ℂ}
    (hG : G.IsHermitian) (f h₁ h₂ : FormFiber n p q) :
    C87.fiberMetricInner G f (h₁ - h₂) =
      C87.fiberMetricInner G f h₁ - C87.fiberMetricInner G f h₂ := by
  rw [sub_eq_add_neg, fiberMetricInner_add_right hG, ← neg_one_smul ℂ h₂,
    C87.fiberMetricInner_smul_right]
  simp [sub_eq_add_neg]

private noncomputable def unitPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else starRingEnd ℂ z / (‖z‖ : ℂ)

private theorem unitPhase_spec (z : ℂ) :
    ‖unitPhase z‖ = 1 ∧ unitPhase z * starRingEnd ℂ (unitPhase z) = 1 ∧
      (unitPhase z * z).re = ‖z‖ := by
  have hnorm : ‖unitPhase z‖ = 1 := by
    by_cases hz : z = 0
    · simp [unitPhase, hz]
    · have hden : ‖(‖z‖ : ℂ)‖ = ‖z‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg z)]
      simp only [unitPhase, hz, ↓reduceIte, norm_div, Complex.norm_conj, hden]
      exact div_self (norm_ne_zero_iff.mpr hz)
  have hsq : unitPhase z * starRingEnd ℂ (unitPhase z) = 1 := by
    rw [Complex.mul_conj', hnorm]
    simp
  have hre : (unitPhase z * z).re = ‖z‖ := by
    by_cases hz : z = 0
    · simp [unitPhase, hz]
    · have hprod : unitPhase z * z = (‖z‖ : ℂ) := by
        simp only [unitPhase, hz, ↓reduceIte]
        rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, sq,
          Complex.ofReal_mul, mul_div_cancel_right₀]
        exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      rw [hprod, Complex.ofReal_re]
  exact ⟨hnorm, hsq, hre⟩

private theorem fiberMetric_two_norm_le {G : Matrix (Fin n) (Fin n) ℂ} (hG : G.PosDef)
    (a b : FormFiber n p q) :
    2 * ‖C87.fiberMetricInner G a b‖ ≤
      C87.fiberMetricNormSq G a + C87.fiberMetricNormSq G b := by
  obtain ⟨_, hα_sq, hα_re⟩ := unitPhase_spec (C87.fiberMetricInner G a b)
  set z := C87.fiberMetricInner G a b
  set α := unitPhase z
  have hexp : C87.fiberMetricInner G (α • a - b) (α • a - b) =
      C87.fiberMetricInner G a a - α * z - starRingEnd ℂ (α * z) +
        C87.fiberMetricInner G b b := by
    rw [fiberMetricInner_sub_left, fiberMetricInner_sub_right hG.isHermitian,
      fiberMetricInner_sub_right hG.isHermitian,
      C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right,
      C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right]
    have hba : C87.fiberMetricInner G b a = starRingEnd ℂ z :=
      C87.fiberMetricInner_symm hG.isHermitian a b
    rw [hba]
    calc (α * (starRingEnd ℂ α * C87.fiberMetricInner G a a) - α * z) -
          (starRingEnd ℂ α * starRingEnd ℂ z - C87.fiberMetricInner G b b)
        = (α * starRingEnd ℂ α) * C87.fiberMetricInner G a a - α * z -
            starRingEnd ℂ (α * z) + C87.fiberMetricInner G b b := by
          rw [map_mul]; ring
      _ = C87.fiberMetricInner G a a - α * z - starRingEnd ℂ (α * z) +
            C87.fiberMetricInner G b b := by
          rw [hα_sq, one_mul]
  have hre : 0 ≤ (C87.fiberMetricInner G a a - α * z - starRingEnd ℂ (α * z) +
      C87.fiberMetricInner G b b).re := by
    have hnn := C87.fiberMetricNormSq_nonneg hG (α • a - b)
    change 0 ≤ (C87.fiberMetricInner G (α • a - b) (α • a - b)).re at hnn
    rwa [hexp] at hnn
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, hα_re] at hre
  change 2 * ‖z‖ ≤ (C87.fiberMetricInner G a a).re + (C87.fiberMetricInner G b b).re
  linarith only [hre]

theorem setting_integrableOn_fiberInner {S : C83.W9.Setting n} {u v : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    IntegrableOn (fun z => S.fiberInner z (u z) (v z)) S.Ω S.dVg := by
  have hu_m := (aestronglyMeasurable_metricMeasure_iff S.isOpen_Ω S.continuousOn_kappa_closure
    (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))).mp hu.1
  have hv_m := (aestronglyMeasurable_metricMeasure_iff S.isOpen_Ω S.continuousOn_kappa_closure
    (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))).mp hv.1
  have hinner_m := aestronglyMeasurable_fiberMetricInner S.isOpen_Ω S.isOpen_Nhd
    S.closure_sub_Nhd S.smooth_G S.posDef_G hu_m hv_m
  have hsum_int : IntegrableOn
      (fun z => (1 / 2 : ℝ) * (S.fiberNormSq z (u z) + S.fiberNormSq z (v z))) S.Ω S.dVg :=
    (hu.2.add hv.2).const_mul (1 / 2 : ℝ)
  refine hsum_int.mono' ((aestronglyMeasurable_metricMeasure_iff S.isOpen_Ω
    S.continuousOn_kappa_closure (fun _ hz => S.kappa_pos (S.closure_sub_Nhd hz))).mpr hinner_m) ?_
  filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
  have hcs := fiberMetric_two_norm_le (S.posDef_G z (S.sub_Nhd hz)) (u z) (v z)
  change ‖C87.fiberMetricInner (S.G z) (u z) (v z)‖ ≤
    (1 / 2 : ℝ) * (C87.fiberMetricNormSq (S.G z) (u z) + C87.fiberMetricNormSq (S.G z) (v z))
  linarith only [hcs]

theorem setting_l2Inner_add_left {S : C83.W9.Setting n} {u₁ u₂ v : PQForm n p q}
    (hu₁ : C83.W9.MemL2Form S u₁) (hu₂ : C83.W9.MemL2Form S u₂) (hv : C83.W9.MemL2Form S v) :
    S.l2Inner (u₁ + u₂) v = S.l2Inner u₁ v + S.l2Inner u₂ v := by
  unfold C83.W9.Setting.l2Inner C83.W9.Setting.fiberInner
  have hfn : (fun z => C87.fiberMetricInner (S.G z) ((u₁ + u₂) z) (v z)) =
      (fun z => C87.fiberMetricInner (S.G z) (u₁ z) (v z)) +
        (fun z => C87.fiberMetricInner (S.G z) (u₂ z) (v z)) := by
    funext z
    exact C87.fiberMetricInner_add_left (S.G z) (u₁ z) (u₂ z) (v z)
  rw [hfn]
  exact integral_add (setting_integrableOn_fiberInner hu₁ hv)
    (setting_integrableOn_fiberInner hu₂ hv)

theorem setting_l2Inner_sub_left {S : C83.W9.Setting n} {u₁ u₂ v : PQForm n p q}
    (hu₁ : C83.W9.MemL2Form S u₁) (hu₂ : C83.W9.MemL2Form S u₂) (hv : C83.W9.MemL2Form S v) :
    S.l2Inner (u₁ - u₂) v = S.l2Inner u₁ v - S.l2Inner u₂ v := by
  rw [sub_eq_add_neg, setting_l2Inner_add_left hu₁ (setting_memL2Form_neg hu₂) hv,
    ← neg_one_smul ℂ u₂, S.l2Inner_smul_left]
  simp [sub_eq_add_neg]

theorem setting_l2Inner_add_right {S : C83.W9.Setting n} {u v₁ v₂ : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hv₁ : C83.W9.MemL2Form S v₁) (hv₂ : C83.W9.MemL2Form S v₂) :
    S.l2Inner u (v₁ + v₂) = S.l2Inner u v₁ + S.l2Inner u v₂ := by
  rw [S.l2Inner_symm (v₁ + v₂) u, setting_l2Inner_add_left hv₁ hv₂ hu, map_add,
    ← S.l2Inner_symm v₁ u, ← S.l2Inner_symm v₂ u]

theorem setting_l2Inner_sub_right {S : C83.W9.Setting n} {u v₁ v₂ : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hv₁ : C83.W9.MemL2Form S v₁) (hv₂ : C83.W9.MemL2Form S v₂) :
    S.l2Inner u (v₁ - v₂) = S.l2Inner u v₁ - S.l2Inner u v₂ := by
  rw [sub_eq_add_neg, setting_l2Inner_add_right hu hv₁ (setting_memL2Form_neg hv₂),
    ← neg_one_smul ℂ v₂, S.l2Inner_smul_right]
  simp [sub_eq_add_neg]

private theorem quadratic_discriminant {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hpoly : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C) :
    B ^ 2 ≤ A * C := by
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      by_contra hne
      have hB_pos : 0 < B := lt_of_le_of_ne hB (Ne.symm hne)
      have hbad := hpoly ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at hbad
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp
      linarith
    simp [hB0, hA0]
  · have hA_pos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmin := hpoly (B / A)
    have hident : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by
      field_simp
      ring
    rw [hident] at hmin
    have hle : B ^ 2 / A ≤ C := by linarith
    exact ((div_le_iff₀ hA_pos).mp hle).trans_eq (mul_comm C A)

private theorem setting_l2Inner_self_re {S : C83.W9.Setting n} {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) : (S.l2Inner u u).re = S.l2NormSq u := by
  change (∫ z in S.Ω, S.fiberInner z (u z) (u z) ∂S.dVg).re =
    ∫ z in S.Ω, (S.fiberInner z (u z) (u z)).re ∂S.dVg
  exact (Complex.reCLM.integral_comp_comm (setting_integrableOn_fiberInner hu hu)).symm

private theorem setting_l2Inner_norm_sq_expand {S : C83.W9.Setting n} {u v : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) (c : ℂ) :
    0 ≤ (c * starRingEnd ℂ c * S.l2Inner u u - c * S.l2Inner u v -
      starRingEnd ℂ (c * S.l2Inner u v) + S.l2Inner v v).re := by
  have hc := setting_memL2Form_smul c hu
  have hnv := setting_memL2Form_neg hv
  have hw := setting_memL2Form_add hc hnv
  have hnn : 0 ≤ (S.l2Inner (c • u + -v) (c • u + -v)).re := by
    rw [setting_l2Inner_self_re hw]
    exact S.l2NormSq_nonneg _
  have hlin : S.l2Inner (c • u + -v) (c • u + -v) =
      c * starRingEnd ℂ c * S.l2Inner u u - c * S.l2Inner u v -
        starRingEnd ℂ (c * S.l2Inner u v) + S.l2Inner v v := by
    have huu : S.l2Inner (c • u) (c • u) = c * starRingEnd ℂ c * S.l2Inner u u := by
      rw [S.l2Inner_smul_left, S.l2Inner_smul_right]; ring
    have huv : S.l2Inner (c • u) (-v) = -(c * S.l2Inner u v) := by
      rw [S.l2Inner_smul_left, ← neg_one_smul ℂ v, S.l2Inner_smul_right]; simp
    have hvu : S.l2Inner (-v) (c • u) = -starRingEnd ℂ (c * S.l2Inner u v) := by
      rw [← neg_one_smul ℂ v, S.l2Inner_smul_left, S.l2Inner_smul_right, S.l2Inner_symm u v]
      simp [map_mul]
    have hvv : S.l2Inner (-v) (-v) = S.l2Inner v v := by
      rw [← neg_one_smul ℂ v, S.l2Inner_smul_left, S.l2Inner_smul_right]; simp
    rw [setting_l2Inner_add_left hc hnv hw, setting_l2Inner_add_right hc hc hnv,
      setting_l2Inner_add_right hnv hc hnv, huu, huv, hvu, hvv]
    ring
  rwa [hlin] at hnn

/-- Cauchy–Schwarz inequality for `C83.W9.Setting.l2Inner`. -/
theorem setting_l2Inner_cauchySchwarz {S : C83.W9.Setting n} {u v : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v) :
    ‖S.l2Inner u v‖ ^ 2 ≤ S.l2NormSq u * S.l2NormSq v := by
  have hspec := unitPhase_spec (S.l2Inner u v)
  refine quadratic_discriminant (S.l2NormSq_nonneg u) (norm_nonneg (S.l2Inner u v))
    (S.l2NormSq_nonneg v) fun t => ?_
  have hnn := setting_l2Inner_norm_sq_expand hu hv ((t : ℂ) * unitPhase (S.l2Inner u v))
  have hcc : ((t : ℂ) * unitPhase (S.l2Inner u v)) *
      starRingEnd ℂ ((t : ℂ) * unitPhase (S.l2Inner u v)) = ((t ^ 2 : ℝ) : ℂ) := by
    rw [map_mul, Complex.conj_ofReal]
    calc (t : ℂ) * unitPhase (S.l2Inner u v) * ((t : ℂ) * starRingEnd ℂ (unitPhase (S.l2Inner u v)))
        = ((t : ℂ) * (t : ℂ)) *
            (unitPhase (S.l2Inner u v) * starRingEnd ℂ (unitPhase (S.l2Inner u v))) := by ring
      _ = ((t ^ 2 : ℝ) : ℂ) * 1 := by rw [hspec.2.1]; push_cast; ring
      _ = ((t ^ 2 : ℝ) : ℂ) := mul_one _
  have hre : (((t : ℂ) * unitPhase (S.l2Inner u v)) * S.l2Inner u v).re =
      t * ‖S.l2Inner u v‖ := by
    rw [mul_assoc, Complex.re_ofReal_mul, hspec.2.2]
  rw [hcc] at hnn
  simp only [Complex.add_re, Complex.sub_re, Complex.conj_re, Complex.re_ofReal_mul,
    setting_l2Inner_self_re hu, setting_l2Inner_self_re hv, hre] at hnn
  linarith

/-- Limit passage in slot 1 of `C83.W9.Setting.l2Inner` from `S.l2NormSq` convergence. -/
theorem setting_tendsto_l2Inner_left_of_tendsto_l2NormSq {S : C83.W9.Setting n}
    {v_m : ℕ → PQForm n p q} {v u : PQForm n p q}
    (hvm : ∀ m, C83.W9.MemL2Form S (v_m m)) (hv : C83.W9.MemL2Form S v)
    (hu : C83.W9.MemL2Form S u)
    (hlim : Tendsto (fun m => S.l2NormSq (v_m m - v)) atTop (𝓝 0)) :
    Tendsto (fun m => S.l2Inner (v_m m) u) atTop (𝓝 (S.l2Inner v u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun m => ‖S.l2Inner (v_m m) u - S.l2Inner v u‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim.const_mul (S.l2NormSq u))
      (fun _ => sq_nonneg _) (fun m => ?_)
    rw [← setting_l2Inner_sub_left (hvm m) hv hu]
    exact (setting_l2Inner_cauchySchwarz (setting_memL2Form_sub (hvm m) hv) hu).trans_eq
      (mul_comm _ _)
  have hsqrt := hsq.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact hsqrt

/-- Limit passage in slot 2 of `C83.W9.Setting.l2Inner` from `S.l2NormSq` convergence. -/
theorem setting_tendsto_l2Inner_right_of_tendsto_l2NormSq {S : C83.W9.Setting n}
    {u v : PQForm n p q} {v_m : ℕ → PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v)
    (hvm : ∀ m, C83.W9.MemL2Form S (v_m m))
    (hlim : Tendsto (fun m => S.l2NormSq (v_m m - v)) atTop (𝓝 0)) :
    Tendsto (fun m => S.l2Inner u (v_m m)) atTop (𝓝 (S.l2Inner u v)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun m => ‖S.l2Inner u (v_m m) - S.l2Inner u v‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim.const_mul (S.l2NormSq u))
      (fun _ => sq_nonneg _) (fun m => ?_)
    rw [← setting_l2Inner_sub_right hu (hvm m) hv]
    exact setting_l2Inner_cauchySchwarz hu (setting_memL2Form_sub (hvm m) hv)
  have hsqrt := hsq.sqrt
  simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
  exact hsqrt

private theorem dzbarLim_eq_of_ext {Ω U' : Set (Cn n)} (hΩ : IsOpen Ω) (hU' : IsOpen U')
    {f g : Cn n → ℂ} (hg : ContDiffOn ℝ 1 g U') (heq : Set.EqOn g f (U' ∩ closure Ω))
    (k : Fin n) {z : Cn n} (hzU' : z ∈ U') (hzcl : z ∈ closure Ω) :
    C83.W9.dzbarLim Ω k f z = dzbar k g z := by
  simp only [C83.W9.dzbarLim, dzbar, dzbarDir, C83.W9.fderivLim_eq_of_ext hΩ hU' hg heq hzU' hzcl]

/-- Smooth forms in `C87.SmoothOnClosure S.Ω v` satisfy `C83.W9.IsWeakDbar S v (S.dbar v)`. -/
theorem setting_isWeakDbar_of_c87SmoothOnClosure (S : C83.W9.Setting n) {v : PQForm n p q}
    (hv : C87.SmoothOnClosure S.Ω v) :
    C83.W9.IsWeakDbar S v (S.dbar v) ∧ v ∈ C83.W9.DomDbar S p q := by
  obtain ⟨U', g, hU', hcl, hg_cd, heq⟩ := C87.smoothOnClosure_iff.mp hv
  have hg_c1 : ContDiffOn ℝ 1 g U' := hg_cd.of_le (by simp)
  have hv_l2 : C83.W9.MemL2Form S v :=
    setting_memL2Form_of_continuousOn_closure (by simpa using hv.continuousOn)
  have hd_eq : Set.EqOn (S.dbar v) (C87.dbarCoord g) (U' ∩ closure S.Ω) := by
    intro z hz
    apply FormFiber.ext
    intro I J
    have hgIJ : ∀ K : MultiIdx n q, ContDiffOn ℝ 1 (PQForm.coeff g I K) U' := fun K =>
      (contDiffOn_piLp (𝕜 := ℝ) 2).mp hg_c1 (I, K)
    have heqIJ : ∀ K : MultiIdx n q,
        Set.EqOn (PQForm.coeff g I K) (PQForm.coeff v I K) (U' ∩ closure S.Ω) := fun K w hw =>
      congrArg (fun f : FormFiber n p q => f (I, K)) (heq hw.2)
    change koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * C83.W9.dzbarLim S.Ω k.1 (PQForm.coeff v I (MultiIdx.erase J k.1 k.2)) z =
      koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff g I (MultiIdx.erase J k.1 k.2)) z
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dzbarLim_eq_of_ext S.isOpen_Ω hU' (hgIJ _) (heqIJ _) k.1 hz.1 hz.2]
  have hdg_cont : ContinuousOn (C87.dbarCoord g) (closure S.Ω) :=
    ((C87.contDiffOn_dbarCoord_top hU' hg_cd).mono hcl).continuousOn
  have hdv_cont : ContinuousOn (S.dbar v) (closure S.Ω) :=
    hdg_cont.congr fun z hz => hd_eq ⟨hcl hz, hz⟩
  have hdv_l2 : C83.W9.MemL2Form S (S.dbar v) :=
    setting_memL2Form_of_continuousOn_closure hdv_cont
  have hv_euclid := (setting_memL2Form_iff_memEuclidL2Form S v).mp hv_l2
  have hdv_euclid := (setting_memL2Form_iff_memEuclidL2Form S (S.dbar v)).mp hdv_l2
  have hweak : C83.W9.IsWeakDbar S v (S.dbar v) := by
    refine ⟨hv_l2, hdv_l2, fun I₀ J ψ hψ => ?_⟩
    have hg_coeff_c1 : ∀ I, ContDiffOn ℝ 1 (PQForm.coeff g I₀ I) S.Ω := fun I =>
      ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hg_c1 (I₀, I)).mono (subset_closure.trans hcl)
    have hg_coeff_l2 : ∀ I, MemLp (S.Ω.indicator (PQForm.coeff g I₀ I)) 2 MeasureTheory.volume := by
      intro I
      have hv_coeff_l2 := ((memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hv_euclid) I₀ I
      have hind : S.Ω.indicator (PQForm.coeff g I₀ I) = S.Ω.indicator (PQForm.coeff v I₀ I) := by
        refine Set.indicator_congr fun z hz => ?_
        exact congrArg (fun f : FormFiber n p q => f (I₀, I)) (heq (subset_closure hz))
      rwa [hind]
    have hdg_coeff_l2 : ∀ J', MemLp
        (S.Ω.indicator (CConvexGromov.classicalDbarCoeff (PQForm.coeff g I₀) J')) 2
        MeasureTheory.volume := by
      intro J'
      have hdv_coeff_l2 := ((memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hdv_euclid) I₀ J'
      have hind : S.Ω.indicator (CConvexGromov.classicalDbarCoeff (PQForm.coeff g I₀) J') =
          koszulSign p • S.Ω.indicator (PQForm.coeff (S.dbar v) I₀ J') := by
        funext z
        by_cases hz : z ∈ S.Ω
        · have hzU : z ∈ U' ∩ closure S.Ω := ⟨hcl (subset_closure hz), subset_closure hz⟩
          have hdz : PQForm.coeff (S.dbar v) I₀ J' z = PQForm.coeff (C87.dbarCoord g) I₀ J' z := by
            change FormFiber.coeff (S.dbar v z) I₀ J' = FormFiber.coeff (C87.dbarCoord g z) I₀ J'
            rw [hd_eq hzU]
          simp only [Set.indicator_of_mem hz, Pi.smul_apply, smul_eq_mul]
          rw [hdz, dbarCoord_eq_classicalDbarCoeff, PQForm.coeff_ofCoeff, ← mul_assoc, ← sq,
            koszulSign_sq, one_mul]
        · simp [hz]
      rw [hind]
      exact hdv_coeff_l2.const_smul (koszulSign p)
    have hscalar := (isWeakDbarOn_of_contDiffOn S.isOpen_Ω (PQForm.coeff g I₀)
      hg_coeff_c1 hg_coeff_l2 hdg_coeff_l2).2.2 J ψ hψ
    have hlhs : (∫ z in S.Ω, PQForm.coeff (S.dbar v) I₀ J z * ψ z) =
        koszulSign p * ∫ z in S.Ω, CConvexGromov.classicalDbarCoeff (PQForm.coeff g I₀) J z * ψ z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
      filter_upwards with z hz
      have hzU : z ∈ U' ∩ closure S.Ω := ⟨hcl (subset_closure hz), subset_closure hz⟩
      have hdz : PQForm.coeff (S.dbar v) I₀ J z = PQForm.coeff (C87.dbarCoord g) I₀ J z := by
        change FormFiber.coeff (S.dbar v z) I₀ J = FormFiber.coeff (C87.dbarCoord g z) I₀ J
        rw [hd_eq hzU]
      rw [hdz, dbarCoord_eq_classicalDbarCoeff, PQForm.coeff_ofCoeff, mul_assoc]
    have hrhs : ∀ k : {i // i ∈ J.1},
        (∫ z in S.Ω, PQForm.coeff g I₀ (MultiIdx.erase J k.1 k.2) z *
            CConvexGromov.dbarPartial k.1 ψ z) =
          ∫ z in S.Ω, PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
      intro k
      refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
      filter_upwards with z hz
      have hgz : PQForm.coeff g I₀ (MultiIdx.erase J k.1 k.2) z =
          PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z := by
        change FormFiber.coeff (g z) I₀ (MultiIdx.erase J k.1 k.2) =
          FormFiber.coeff (v z) I₀ (MultiIdx.erase J k.1 k.2)
        rw [heq (subset_closure hz)]
      rw [hgz, dzbar_eq_dbarPartial]
    rw [hlhs, hscalar, mul_neg]
    simp only [hrhs]
  exact ⟨hweak, S.dbar v, hweak⟩

/-- Degree `(p, q - 1) → (p, q)` inclusion `C87.SmoothOnClosure S.Ω v → C83.W9.IsWeakDbarPred S v (S.dbarPred v)`. -/
theorem setting_isWeakDbarPred_of_c87SmoothOnClosure (S : C83.W9.Setting n)
    {v : PQForm n p (q - 1)} (hv : C87.SmoothOnClosure S.Ω v) :
    C83.W9.IsWeakDbarPred S v (S.dbarPred v) := by
  cases q with
  | zero =>
    have hv_l2 : C83.W9.MemL2Form S v :=
      setting_memL2Form_of_continuousOn_closure (by simpa using hv.continuousOn)
    refine ⟨hv_l2, ?_, fun I₀ J ψ _ => ?_⟩
    · rw [C83.W9.Setting.dbarPred_zero_deg]; exact C83.W9.MemL2Form.zero S
    · have hJ : J = default := Subsingleton.elim J default
      subst hJ
      rw [C83.W9.Setting.dbarPred_zero_deg]
      simp
  | succ r => exact (setting_isWeakDbar_of_c87SmoothOnClosure S hv).1

private theorem memLp_cs_mul {φ f : Cn n → ℂ}
    (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (hf : MemLp f 2 MeasureTheory.volume) :
    MemLp (fun x => φ x * f x) 2 MeasureTheory.volume := by
  obtain ⟨C, hC⟩ := hφc.isCompact.exists_bound_of_continuousOn hφ.continuousOn
  refine (hf.norm.const_smul (max C 0)).mono'
    (hφ.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [norm_mul, Pi.smul_apply, smul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  by_cases hx : x ∈ tsupport φ
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right _ _

/-- Cutoff product rule for `C83.W9.IsWeakDbarPred`: for `χ ∈ C_c^∞(ℂⁿ)` and `IsWeakDbarPred S v g`,
`χ • v` satisfies `IsWeakDbarPred S (χ • v) g_cut`, where `g_cut = χ • g + ∂̄ χ ∧ v`. -/
theorem setting_isWeakDbarPred_cutoff (S : C83.W9.Setting n)
    {v : PQForm n p (q - 1)} {g : PQForm n p q} (hweak : C83.W9.IsWeakDbarPred S v g)
    (χ : Cn n → ℂ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    let v_cut : PQForm n p (q - 1) := fun z => χ z • v z
    let g_cut : PQForm n p q := fun z => χ z • g z +
      (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 χ w * PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) z
    C83.W9.IsWeakDbarPred S v_cut g_cut := by
  intro v_cut g_cut
  have hv_e := (setting_memL2Form_iff_memEuclidL2Form S v).mp hweak.1
  have hg_e := (setting_memL2Form_iff_memEuclidL2Form S g).mp hweak.2.1
  have hv_lp := (memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hv_e
  have hg_lp := (memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mp hg_e
  cases q with
  | zero =>
    have hv_cut_lp : ∀ I₀ I,
        MemLp (S.Ω.indicator (PQForm.coeff v_cut I₀ I)) 2 MeasureTheory.volume := by
      intro I₀ I
      have h1 := memLp_cs_mul hχ.continuous hχc (hv_lp I₀ I)
      refine h1.ae_eq (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ S.Ω
      · simp only [Set.indicator_of_mem hz]
        change χ z * PQForm.coeff v I₀ I z = FormFiber.coeff (χ z • v z) I₀ I
        rw [FormFiber.coeff_smul]
        rfl
      · simp [hz]
    have hg_cut_lp : ∀ I₀ J,
        MemLp (S.Ω.indicator (PQForm.coeff g_cut I₀ J)) 2 MeasureTheory.volume := by
      intro I₀ J
      have hJ : J = default := Subsingleton.elim J default
      subst hJ
      have h1 := memLp_cs_mul hχ.continuous hχc (hg_lp I₀ default)
      refine h1.ae_eq (ae_of_all _ fun z => ?_)
      have hJ_empty : (default : MultiIdx n 0).1 = ∅ :=
        Finset.card_eq_zero.mp (default : MultiIdx n 0).2
      have hg_eq : PQForm.coeff g_cut I₀ default z = χ z * PQForm.coeff g I₀ default z := by
        change FormFiber.coeff (g_cut z) I₀ default = χ z * FormFiber.coeff (g z) I₀ default
        dsimp only [g_cut]
        rw [FormFiber.coeff_add, FormFiber.coeff_smul]
        change χ z * FormFiber.coeff (g z) I₀ default +
            PQForm.coeff (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 χ w *
                PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) I₀ default z = _
        rw [PQForm.coeff_ofCoeff]
        simp [hJ_empty]
      by_cases hz : z ∈ S.Ω
      · simp only [Set.indicator_of_mem hz]
        rw [hg_eq]
      · simp [hz]
    have hv_cut_m : C83.W9.MemL2Form S v_cut :=
      (setting_memL2Form_iff_memEuclidL2Form S v_cut).mpr
        ((memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr hv_cut_lp)
    have hg_cut_m : C83.W9.MemL2Form S g_cut :=
      (setting_memL2Form_iff_memEuclidL2Form S g_cut).mpr
        ((memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr hg_cut_lp)
    refine ⟨hv_cut_m, hg_cut_m, fun I₀ J ψ _ => ?_⟩
    have hJ : J = default := Subsingleton.elim J default
    subst hJ
    have hJ_empty : (default : MultiIdx n 0).1 = ∅ :=
      Finset.card_eq_zero.mp (default : MultiIdx n 0).2
    have hg0 : euclidL2NormSq S.Ω (0 - g) = 0 :=
      euclidL2NormSq_eq_zero_of_isDistributionalDbarPred_zero S.isOpen_Ω hg_e hweak.2.2
    have hgae : g =ᵐ[MeasureTheory.volume.restrict S.Ω] 0 := by
      have hint : IntegrableOn (fun z => ‖(0 - g) z‖ ^ 2) S.Ω MeasureTheory.volume := by
        simpa using hg_e.2
      have h0 := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ fun z => sq_nonneg ‖(0 - g) z‖) hint).mp hg0
      filter_upwards [h0] with z hz
      have hn : ‖(0 - g) z‖ = 0 := sq_eq_zero_iff.mp hz
      simpa using norm_eq_zero.mp hn
    have hlhs0 : (∫ z in S.Ω, PQForm.coeff g_cut I₀ default z * ψ z) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hgae] with z hz
      have h0 : FormFiber.coeff (g z) I₀ default = 0 := by rw [hz]; rfl
      change FormFiber.coeff (g_cut z) I₀ default * ψ z = 0
      dsimp only [g_cut]
      rw [FormFiber.coeff_add, FormFiber.coeff_smul]
      change (χ z * FormFiber.coeff (g z) I₀ default +
          PQForm.coeff (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 χ w *
              PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) I₀ default z) * ψ z = 0
      rw [PQForm.coeff_ofCoeff, h0, mul_zero, zero_add]
      simp [hJ_empty]
    rw [hlhs0]
    simp
  | succ r =>
    have hweak_on : ∀ I₀ : MultiIdx n p, IsWeakDbarOn S.Ω (fun I => PQForm.coeff v I₀ I)
        (fun J z => koszulSign p * PQForm.coeff g I₀ J z) :=
      isWeakDbarOn_of_distributional hv_lp hg_lp hweak.2.2
    have hcut_on : ∀ I₀ : MultiIdx n p,
        IsWeakDbarOn S.Ω
          (fun I x => S.Ω.indicator (fun y => χ y * PQForm.coeff v I₀ I y) x)
          (fun J x => S.Ω.indicator (fun y => χ y * (koszulSign p * PQForm.coeff g I₀ J y) +
            ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * CConvexGromov.dbarPartial k.1 χ y *
              PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) y) x) :=
      fun I₀ => (isWeakDbarOn_cutoff S.isOpen_Ω (hweak_on I₀) χ hχ hχc).1
    have hv_cut_lp : ∀ I₀ I,
        MemLp (S.Ω.indicator (PQForm.coeff v_cut I₀ I)) 2 MeasureTheory.volume := by
      intro I₀ I
      have heq : S.Ω.indicator (PQForm.coeff v_cut I₀ I) =
          S.Ω.indicator (fun y => χ y * PQForm.coeff v I₀ I y) := by
        funext z; by_cases hz : z ∈ S.Ω <;> simp [v_cut, hz, PQForm.coeff]
      have hind : S.Ω.indicator (S.Ω.indicator (fun y => χ y * PQForm.coeff v I₀ I y)) =
          S.Ω.indicator (fun y => χ y * PQForm.coeff v I₀ I y) := by
        funext z; by_cases hz : z ∈ S.Ω <;> simp [hz]
      rw [heq, ← hind]
      exact (hcut_on I₀).1 I
    have hg_cut_lp : ∀ I₀ J,
        MemLp (S.Ω.indicator (PQForm.coeff g_cut I₀ J)) 2 MeasureTheory.volume := by
      intro I₀ J
      have heq : S.Ω.indicator (PQForm.coeff g_cut I₀ J) =
          koszulSign p • S.Ω.indicator (fun x => S.Ω.indicator (fun y =>
            χ y * (koszulSign p * PQForm.coeff g I₀ J y) +
            ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * CConvexGromov.dbarPartial k.1 χ y *
              PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) y) x) := by
        funext z
        by_cases hz : z ∈ S.Ω
        · simp only [Set.indicator_of_mem hz, Pi.smul_apply, smul_eq_mul]
          have hc : PQForm.coeff g_cut I₀ J z =
              χ z * PQForm.coeff g I₀ J z + koszulSign p * ∑ k ∈ J.1.attach,
                wedgeSign J.1 k.1 * dzbar k.1 χ z *
                  PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z := by
            change FormFiber.coeff (g_cut z) I₀ J = _
            dsimp only [g_cut]
            rw [FormFiber.coeff_add, FormFiber.coeff_smul]
            change χ z * PQForm.coeff g I₀ J z +
                PQForm.coeff (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
                  wedgeSign J.1 k.1 * dzbar k.1 χ w *
                    PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) I₀ J z = _
            rw [PQForm.coeff_ofCoeff]
            rfl
          rw [hc, mul_add, Finset.mul_sum]
          simp_rw [dzbar_eq_dbarPartial]
          congr 1
          · calc χ z * PQForm.coeff g I₀ J z
                = (koszulSign p ^ 2) * (χ z * PQForm.coeff g I₀ J z) := by
                    rw [koszulSign_sq, one_mul]
              _ = koszulSign p * (χ z * (koszulSign p * PQForm.coeff g I₀ J z)) := by ring
          · rw [Finset.mul_sum]
        · simp [hz]
      rw [heq]
      exact ((hcut_on I₀).2.1 J).const_smul (koszulSign p)
    have hv_cut_m : C83.W9.MemL2Form S v_cut :=
      (setting_memL2Form_iff_memEuclidL2Form S v_cut).mpr
        ((memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr hv_cut_lp)
    have hg_cut_m : C83.W9.MemL2Form S g_cut :=
      (setting_memL2Form_iff_memEuclidL2Form S g_cut).mpr
        ((memEuclidL2Form_iff_memLp_coeff S.isOpen_Ω).mpr hg_cut_lp)
    refine ⟨hv_cut_m, hg_cut_m, fun I₀ J ψ hψ => ?_⟩
    have hweak_I₀ := (hcut_on I₀).2.2 J ψ hψ
    have hlhs : (∫ z in S.Ω, PQForm.coeff g_cut I₀ J z * ψ z) =
        koszulSign p * ∫ z in S.Ω, S.Ω.indicator (fun y =>
          χ y * (koszulSign p * PQForm.coeff g I₀ J y) +
          ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * CConvexGromov.dbarPartial k.1 χ y *
            PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) y) z * ψ z := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
      filter_upwards with z hz
      simp only [Set.indicator_of_mem hz]
      have hc : PQForm.coeff g_cut I₀ J z =
          χ z * PQForm.coeff g I₀ J z + koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 χ z *
              PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z := by
        change FormFiber.coeff (g_cut z) I₀ J = _
        dsimp only [g_cut]
        rw [FormFiber.coeff_add, FormFiber.coeff_smul]
        change χ z * PQForm.coeff g I₀ J z +
            PQForm.coeff (PQForm.ofCoeff fun I₀ J w => koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 χ w *
                PQForm.coeff v I₀ (MultiIdx.erasePred J k.1 k.2) w) I₀ J z = _
        rw [PQForm.coeff_ofCoeff]
        rfl
      rw [hc]
      simp_rw [dzbar_eq_dbarPartial]
      have hks2 := koszulSign_sq p
      calc (χ z * PQForm.coeff g I₀ J z + koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * CConvexGromov.dbarPartial k.1 χ z *
                PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z) * ψ z
          = koszulSign p ^ 2 * (χ z * PQForm.coeff g I₀ J z) * ψ z +
              koszulSign p * (∑ k ∈ J.1.attach,
                wedgeSign J.1 k.1 * CConvexGromov.dbarPartial k.1 χ z *
                  PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z) * ψ z := by
              rw [hks2]; ring
        _ = koszulSign p * ((χ z * (koszulSign p * PQForm.coeff g I₀ J z) +
              ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * CConvexGromov.dbarPartial k.1 χ z *
                PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) z) * ψ z) := by ring
    have hrhs : ∀ k : {i // i ∈ J.1},
        (∫ z in S.Ω, S.Ω.indicator (fun y => χ y * PQForm.coeff v I₀ (MultiIdx.erase J k.1 k.2) y) z *
            CConvexGromov.dbarPartial k.1 ψ z) =
          ∫ z in S.Ω, PQForm.coeff v_cut I₀ (MultiIdx.erasePred J k.1 k.2) z * dzbar k.1 ψ z := by
      intro k
      refine setIntegral_congr_ae S.isOpen_Ω.measurableSet ?_
      filter_upwards with z hz
      simp only [Set.indicator_of_mem hz, dzbar_eq_dbarPartial]
      rfl
    rw [hlhs, hweak_I₀, mul_neg]
    simp only [hrhs]

end W9SettingAdapters

end Catlin.Standard.DbarTheory.W9Friedrichs

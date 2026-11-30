import Catlin.Standard.FourierSobolev.KN.RegEll.Infra
import CConvexGromov.Paper.S18.Lem_18_27_25
import CConvexGromov.Paper.S18.Lem_18_27_10
import CConvexGromov.Paper.S18.Lem_18_27_11
import CConvexGromov.Standard.KohnNirenberg.K13Shear
import CConvexGromov.Standard.KohnNirenberg.K13H1
import CConvexGromov.Standard.KohnNirenberg.Cover

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.H1Mem

Sub-goal A2 of `pf-p10-kn-regularizeElliptic` (`pf-p10-kn-re-h1mem`): the `H¹`-graph closure of
`SmoothDomQ S p q` lies coefficientwise in `MemHsOn S.Ω 1`.

Route: each coefficient `f` lies in `L²(Ω)` with `L²(Ω)` weak derivatives in every real direction
(`HasWeakGradOn`). A finite partition of unity (`exists_bump_family`) over `bΩ` reduces
`MemHsOn Ω 1 f` to
* interior pieces `ψ f`, `tsupport ψ ⊆ Ω` compact: the zero extension has global `L²` weak
  derivatives, hence lies in `H¹` (`sobolevNormSqFn_one_le_of_isWeakDeriv`);
* boundary pieces `ψ f`, `tsupport ψ` in a graph-chart ball (`lem_18_27_10`): shear-flatten,
  even reflection across the hyperplane (global weak derivatives via `K25Weak`), pull back
  (`sobolevNormSqFn_one_pull_le`).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section H1MembershipHelpers

variable {n : ℕ}

/-- `f ∈ L²(Ω)` with an `L²(Ω)` weak derivative in every real direction (tested against
`C_c^∞(Ω)`). -/
private def HasWeakGradOn (Ω : Set (Cn n)) (f : Cn n → ℂ) : Prop :=
  MemLp f 2 (volume.restrict Ω) ∧ ∀ w : Cn n, ∃ g : Cn n → ℂ, MemLp g 2 (volume.restrict Ω) ∧
    ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ z in Ω, f z * fderiv ℝ ψ z w = -∫ z in Ω, g z * ψ z

/-- Local `H¹(Ω)` membership of `f` on `U`: every `C_c^∞` cutoff supported in `U` gives
`ψ f ∈ H¹(Ω)`. -/
private def LocMemH1On (Ω U : Set (Cn n)) (f : Cn n → ℂ) : Prop :=
  ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
    W9KohnNirenberg.MemHsOn Ω 1 (fun z => ψ z * f z)

/-- Multiplying an `L²` function by a continuous compactly supported function stays in `L²`. -/
private lemma memLp_mul_of_cont {μ : Measure (Cn n)} {f η : Cn n → ℂ} (hf : MemLp f 2 μ)
    (hη : Continuous η) (hηc : HasCompactSupport η) : MemLp (fun z => η z * f z) 2 μ := by
  obtain ⟨C, hC⟩ := hη.bounded_above_of_compact_support hηc
  refine MemLp.of_le_mul (c := C) hf (hη.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC z) (norm_nonneg _)

/-- `L²(Ω)` times a continuous compactly supported function is integrable on `Ω`. -/
private lemma integrable_mul_of_cont {Ω : Set (Cn n)} {f η : Cn n → ℂ}
    (hf : MemLp f 2 (volume.restrict Ω)) (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable (fun z => f z * η z) (volume.restrict Ω) :=
  hf.integrable_mul
    ((CConvexGromov.Standard.Mkh.memLp_two_of_continuous_hasCompactSupport hη hηc).restrict Ω)

/-- Coefficients of an `L²_g` form are Euclidean `L²(Ω)`. -/
private lemma memLp_coeff_aux {p q : ℕ} (S : C83.W9.Setting n) {u : PQForm n p q}
    (hu : C83.W9.MemL2Form S u) (I : MultiIdx n p) (J : MultiIdx n q) :
    MemLp (PQForm.coeff u I J) 2 (volume.restrict S.Ω) := by
  rw [W9KohnNirenberg.memL2Form_iff_memEuclidL2Form] at hu
  have hm : AEStronglyMeasurable (PQForm.coeff u I J) (volume.restrict S.Ω) :=
    (EuclideanSpace.proj (I, J) : FormFiber n p q →L[ℂ] ℂ).continuous.comp_aestronglyMeasurable hu.1
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  refine hu.2.mono' (hm.norm.pow 2) ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖PQForm.coeff u I J z‖ ≤ ‖u z‖ := PiLp.norm_apply_le (u z) (I, J)
  exact sq_le_sq' (by linarith [norm_nonneg (PQForm.coeff u I J z)]) hle

/-- Step 0: coefficients of a form in the `H¹`-graph closure have weak gradients on `Ω`. -/
private lemma hasWeakGradOn_coeff {p q : ℕ} (S : C83.W9.Setting n) {a : PQForm n p q}
    (ha : InSmoothH1Closure S p q a) (I : MultiIdx n p) (J : MultiIdx n q) :
    HasWeakGradOn S.Ω (PQForm.coeff a I J) := by
  classical
  obtain ⟨hdom, hweak, -⟩ := ha
  obtain ⟨g₀, hg₀⟩ := hdom.1
  have hf : MemLp (PQForm.coeff a I J) 2 (volume.restrict S.Ω) := memLp_coeff_aux S hg₀.1 I J
  refine ⟨hf, fun w => ?_⟩
  let b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n) :=
    (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).map (W9KohnNirenberg.cnRealEquiv n).symm
  have hb : ∀ k, b k = coordVec n k := fun k => by
    simp [b, coordVec, EuclideanSpace.basisFun_apply]
  choose g hg using hweak
  let c : Fin (2 * n) → ℂ := fun k => ((inner ℝ (b k) w : ℝ) : ℂ)
  let G : Fin (2 * n) → Cn n → ℂ := fun k => PQForm.coeff (g k) I J
  have hG : ∀ k, MemLp (G k) 2 (volume.restrict S.Ω) := fun k =>
    memLp_coeff_aux S (hg k).2.1 I J
  refine ⟨fun z => ∑ k, c k * G k z, ?_, ?_⟩
  · exact memLp_finsetSum _ (fun k _ => (hG k).const_mul (c k))
  · intro ψ hψ hψc hψΩ
    have hdir : ∀ z, fderiv ℝ ψ z w = ∑ k, c k * fderiv ℝ ψ z (coordVec n k) := by
      intro z
      conv_lhs => rw [← b.sum_repr' w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, Complex.real_smul]
      simp only [c, hb k]
    have hk : ∀ k, ∫ z in S.Ω, PQForm.coeff a I J z * fderiv ℝ ψ z (coordVec n k) =
        -∫ z in S.Ω, G k z * ψ z := fun k => (hg k).2.2 I J ψ ⟨hψ, hψc, hψΩ⟩
    have hcont_d : ∀ k, Continuous (fun z => fderiv ℝ ψ z (coordVec n k)) := fun k =>
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have L : ∫ z in S.Ω, PQForm.coeff a I J z * fderiv ℝ ψ z w =
        ∑ k, c k * ∫ z in S.Ω, PQForm.coeff a I J z * fderiv ℝ ψ z (coordVec n k) := by
      simp_rw [hdir, Finset.mul_sum]
      rw [integral_finset_sum _ (fun k _ => ?_)]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← integral_const_mul]
        congr 1
        funext z
        ring
      · refine ((integrable_mul_of_cont hf (hcont_d k)
          (hψc.fderiv_apply (𝕜 := ℝ) _)).const_mul (c k)).congr ?_
        exact Filter.Eventually.of_forall fun z => by ring
    have R : ∫ z in S.Ω, (∑ k, c k * G k z) * ψ z = ∑ k, c k * ∫ z in S.Ω, G k z * ψ z := by
      simp_rw [Finset.sum_mul]
      rw [integral_finset_sum _ (fun k _ => ?_)]
      · refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← integral_const_mul]
        congr 1
        funext z
        ring
      · refine ((integrable_mul_of_cont (hG k) hψ.continuous hψc).const_mul (c k)).congr ?_
        exact Filter.Eventually.of_forall fun z => by ring
    rw [L, R]
    simp_rw [hk, mul_neg, Finset.sum_neg_distrib]

/-- Step 1: global `L²` weak derivatives along the coordinate basis give `H¹(ℂⁿ)`. -/
private lemma memHs_one_of_hasWeakDeriv {F : Cn n → ℂ} (hF : MemLp F 2 volume)
    (hD : ∀ k : Fin (2 * n), ∃ D : Cn n → ℂ,
      CConvexGromov.Standard.Mkh.HasWeakDeriv (coordVec n k) F D) :
    W9KohnNirenberg.MemHs 1 F := by
  let b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n) :=
    (EuclideanSpace.basisFun (Fin (2 * n)) ℝ).map (W9KohnNirenberg.cnRealEquiv n).symm
  have hb : ∀ k, b k = coordVec n k := fun k => by
    simp [b, coordVec, EuclideanSpace.basisFun_apply]
  choose g hg using hD
  let G : Fin (2 * n) → CConvexGromov.L2Fn n := fun k => (hg k).2.1.toLp (g k)
  have his : ∀ k : Fin (2 * n),
      CConvexGromov.Standard.KohnNirenberg.IsWeakDeriv (b k) (hF.toLp F) (G k) := by
    intro k φ hφ_cd hφ_cs
    have hintL : (fun y => (hF.toLp F : Cn n → ℂ) y * (fderiv ℝ φ y) (b k)) =ᵐ[volume]
        fun y => F y * (fderiv ℝ φ y) (b k) := by
      filter_upwards [hF.coeFn_toLp] with y hy
      rw [hy]
    have hintR : (fun y => (G k : Cn n → ℂ) y * φ y) =ᵐ[volume] fun y => g k y * φ y := by
      filter_upwards [(hg k).2.1.coeFn_toLp] with y hy
      rw [hy]
    rw [integral_congr_ae hintL, integral_congr_ae hintR, hb k]
    exact (hg k).2.2 φ hφ_cd hφ_cs
  have hlt : CConvexGromov.sobolevNormSqFn 1 0 (hF.toLp F) < ⊤ :=
    (CConvexGromov.Standard.KohnNirenberg.sobolevNormSqFn_one_le_of_isWeakDeriv b his).trans_lt
      ENNReal.ofReal_lt_top
  exact (W9KohnNirenberg.memHs_iff_cc_sobolevNormSqFn_lt_top 1 F).mpr ⟨hF, hlt⟩

/-- Step 2: the localised zero extension `1_Ω ψ f` satisfies the weak derivative identity against
every `C_c^∞` test function `φ` with `tsupport ψ ∩ tsupport φ ⊆ Ω`. -/
private lemma weak_identity_localize {Ω : Set (Cn n)} (hΩ : MeasurableSet Ω)
    {f g : Cn n → ℂ} {w : Cn n} (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (hfg : ∀ ψ : Cn n → ℂ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ z in Ω, f z * fderiv ℝ ψ z w = -∫ z in Ω, g z * ψ z)
    {ψ : Cn n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hsupp : tsupport ψ ∩ tsupport φ ⊆ Ω) :
    ∫ x, Ω.indicator (fun z => ψ z * f z) x * fderiv ℝ φ x w =
      -∫ x, Ω.indicator (fun z => ψ z * g z + fderiv ℝ ψ z w * f z) x * φ x := by
  classical
  let h1 : Cn n → ℂ := fun z => ψ z * φ z
  have hh1_cd : ContDiff ℝ ∞ h1 := hψ.mul hφ
  have hh1_cs : HasCompactSupport h1 := hψc.mul_right
  have hh1_sub : tsupport h1 ⊆ Ω := fun x hx =>
    hsupp ⟨tsupport_mul_subset_left (f := ψ) (g := φ) hx,
      tsupport_mul_subset_right (f := ψ) (g := φ) hx⟩
  have hderiv : ∀ z, fderiv ℝ h1 z w = ψ z * fderiv ℝ φ z w + φ z * fderiv ℝ ψ z w := by
    intro z
    have h := fderiv_mul (𝕜 := ℝ) (hψ.differentiable (by simp) z) (hφ.differentiable (by simp) z)
    change fderiv ℝ (ψ * φ) z w = _
    rw [h]
    simp [smul_eq_mul]
  have key := hfg h1 hh1_cd hh1_cs hh1_sub
  have hcont_d : ∀ {u : Cn n → ℂ}, ContDiff ℝ ∞ u → Continuous (fun z => fderiv ℝ u z w) :=
    fun hu => (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  have I1 : Integrable (fun z => f z * fderiv ℝ h1 z w) (volume.restrict Ω) :=
    integrable_mul_of_cont hf (hcont_d hh1_cd) (hh1_cs.fderiv_apply (𝕜 := ℝ) w)
  have I2 : Integrable (fun z => f z * (φ z * fderiv ℝ ψ z w)) (volume.restrict Ω) :=
    integrable_mul_of_cont hf (hφ.continuous.mul (hcont_d hψ))
      ((hψc.fderiv_apply (𝕜 := ℝ) w).mul_left)
  have I3 : Integrable (fun z => g z * h1 z) (volume.restrict Ω) :=
    integrable_mul_of_cont hg hh1_cd.continuous hh1_cs
  have e1 : ∫ x, Ω.indicator (fun z => ψ z * f z) x * fderiv ℝ φ x w =
      ∫ x in Ω, (f x * fderiv ℝ h1 x w - f x * (φ x * fderiv ℝ ψ x w)) := by
    rw [← integral_indicator hΩ]
    congr 1
    funext x
    by_cases hx : x ∈ Ω
    · simp only [Set.indicator_of_mem hx, hderiv]
      ring
    · simp [Set.indicator_of_notMem hx]
  have e2 : ∫ x, Ω.indicator (fun z => ψ z * g z + fderiv ℝ ψ z w * f z) x * φ x =
      ∫ x in Ω, (g x * h1 x + f x * (φ x * fderiv ℝ ψ x w)) := by
    rw [← integral_indicator hΩ]
    congr 1
    funext x
    by_cases hx : x ∈ Ω
    · simp only [Set.indicator_of_mem hx, h1]
      ring
    · simp [Set.indicator_of_notMem hx]
  rw [e1, e2, integral_sub I1 I2, integral_add I3 I2, key]
  ring

/-- Step 3 (interior pieces): `ψ f ∈ H¹(Ω)` for every `ψ ∈ C_c^∞(Ω)`. -/
private lemma locMemH1On_interior {Ω : Set (Cn n)} (hΩ : MeasurableSet Ω) {f : Cn n → ℂ}
    (hf : HasWeakGradOn Ω f) : LocMemH1On Ω Ω f := by
  intro ψ hψ hψc hψΩ
  have hmemF : MemLp (Ω.indicator (fun z => ψ z * f z)) 2 volume :=
    (memLp_indicator_iff_restrict hΩ).mpr (memLp_mul_of_cont hf.1 hψ.continuous hψc)
  have hD : ∀ k : Fin (2 * n), ∃ D : Cn n → ℂ,
      CConvexGromov.Standard.Mkh.HasWeakDeriv (coordVec n k)
        (Ω.indicator (fun z => ψ z * f z)) D := by
    intro k
    obtain ⟨g, hg, hfg⟩ := hf.2 (coordVec n k)
    have hdψ : Continuous (fun z => fderiv ℝ ψ z (coordVec n k)) :=
      (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdψc : HasCompactSupport (fun z => fderiv ℝ ψ z (coordVec n k)) :=
      hψc.fderiv_apply (𝕜 := ℝ) _
    refine ⟨Ω.indicator (fun z => ψ z * g z + fderiv ℝ ψ z (coordVec n k) * f z), hmemF, ?_, ?_⟩
    · exact (memLp_indicator_iff_restrict hΩ).mpr
        ((memLp_mul_of_cont hg hψ.continuous hψc).add (memLp_mul_of_cont hf.1 hdψ hdψc))
    · intro φ hφ hφc
      exact weak_identity_localize hΩ hf.1 hg hfg hψ hψc hφ hφc (fun x hx => hψΩ hx.1)
  exact ⟨_, memHs_one_of_hasWeakDeriv hmemF hD, indicator_ae_eq_restrict hΩ⟩

/-- Step 4a: a flattening shear chart at a boundary point (`lem_18_27_10`, `k11_graphChart_mem_iff`):
on `B(p, r)`, `x ∈ Ω ↔ ⟨Φ x, e⟩ < ⟨p, e⟩` with `Φ = S.shear`, `e = S.e`. -/
private lemma exists_flat_chart {Ω : Set (Cn n)} (hΩs : CConvexGromov.HasSmoothBoundary Ω)
    {p : Cn n} (hp : p ∈ frontier Ω) :
    ∃ (S : CConvexGromov.Standard.KohnNirenberg.ShearData n) (r : ℝ), 0 < r ∧
      ∀ x ∈ Metric.ball p r, (x ∈ Ω ↔ inner ℝ (S.shear x) S.e < inner ℝ p S.e) := by
  obtain ⟨χc⟩ := CConvexGromov.Paper.lem_18_27_10 hΩs hp
  refine ⟨χc.toShearData, χc.r, χc.r_pos, fun x hx => ?_⟩
  rw [CConvexGromov.Standard.KohnNirenberg.k11_graphChart_mem_iff χc.toShearData Ω p χc rfl x hx,
    inner_sub_left, sub_neg]

section FlatChart

open CConvexGromov CConvexGromov.Standard.KohnNirenberg Filter

/-- Local weak derivative on `U` of an `L²` function, tested against `C_c^∞(U)`. -/
private def WDOn (U : Set (Cn n)) (a : Cn n) (w F : L2Fn n) : Prop :=
  ∀ φ : Cn n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∫ x, (w : Cn n → ℂ) x * fderiv ℝ φ x a = -∫ x, (F : Cn n → ℂ) x * φ x

private lemma WDOn.mono {U V : Set (Cn n)} {a : Cn n} {w F : L2Fn n} (h : WDOn U a w F)
    (hVU : V ⊆ U) : WDOn V a w F :=
  fun φ hφ hφc hφV => h φ hφ hφc (hφV.trans hVU)

/-- Step 4b.i (x-side): the localised zero extension `1_Ω ψ f` has local weak derivatives on
`Ω ∪ (tsupport ψ)ᶜ`. -/
private lemma wdOn_localized {Ω : Set (Cn n)} (hΩ : MeasurableSet Ω) {f : Cn n → ℂ}
    (hf : HasWeakGradOn Ω f) {ψ : Cn n → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hw : MemLp (Ω.indicator (fun z => ψ z * f z)) 2 volume) (a : Cn n) :
    ∃ F : L2Fn n, WDOn (Ω ∪ (tsupport ψ)ᶜ) a (hw.toLp _) F := by
  obtain ⟨g, hg, hfg⟩ := hf.2 a
  have hdψ : Continuous (fun z => fderiv ℝ ψ z a) :=
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdψc : HasCompactSupport (fun z => fderiv ℝ ψ z a) := hψc.fderiv_apply (𝕜 := ℝ) _
  have hD : MemLp (Ω.indicator (fun z => ψ z * g z + fderiv ℝ ψ z a * f z)) 2 volume :=
    (memLp_indicator_iff_restrict hΩ).mpr
      ((memLp_mul_of_cont hg hψ.continuous hψc).add (memLp_mul_of_cont hf.1 hdψ hdψc))
  refine ⟨hD.toLp _, fun φ hφ hφc hφU => ?_⟩
  have hsupp : tsupport ψ ∩ tsupport φ ⊆ Ω := fun x hx => by
    rcases hφU hx.2 with h | h
    · exact h
    · exact absurd hx.1 h
  have hL : ∫ x, ((hw.toLp _ : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x a =
      ∫ x, Ω.indicator (fun z => ψ z * f z) x * fderiv ℝ φ x a :=
    integral_congr_ae (hw.coeFn_toLp.mono fun x hx => congrArg (· * fderiv ℝ φ x a) hx)
  have hR : ∫ x, ((hD.toLp _ : L2Fn n) : Cn n → ℂ) x * φ x =
      ∫ x, Ω.indicator (fun z => ψ z * g z + fderiv ℝ ψ z a * f z) x * φ x :=
    integral_congr_ae (hD.coeFn_toLp.mono fun x hx => congrArg (· * φ x) hx)
  rw [hL, hR]
  exact weak_identity_localize hΩ hf.1 hg hfg hψ hψc hφ hφc hsupp

/-- Step 4b.ii: the chain rule `isWeakDeriv_pull` for local weak derivatives. -/
private lemma wdOn_pull (S : ShearData n) (hmp : MeasurePreserving S.shear volume volume)
    {K : NNReal} (hK : LipschitzWith K S.shear) {U : Set (Cn n)} (v : Cn n) {w Fv Fe : L2Fn n}
    (hv : WDOn U v w Fv) (he : WDOn U S.e w Fe) :
    WDOn (S.shear ⁻¹' U) v (S.pull w)
      (S.pull Fv - mulFn (fun x => ((fderiv ℝ S.h x v : ℝ) : ℂ)) (S.pull Fe)) := by
  intro φ hφ hφc hφU
  set Φ := S.shear with hΦ
  have hemb : MeasurableEmbedding Φ := Φ.toMeasurableEquiv.measurableEmbedding
  set g : Cn n → ℂ := fun x => ((fderiv ℝ S.h x v : ℝ) : ℂ) with hg
  have hgc : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ S.h) := (contDiff_infty_iff_fderiv.mp S.smooth).2
    exact Complex.ofRealCLM.contDiff.comp (h1.clm_apply contDiff_const)
  have hgd : Differentiable ℝ g := hgc.differentiable (by simp)
  have hgΦ : ∀ x, g (Φ x) = g x := fun x => by
    simp only [hg, hΦ, S.fderiv_h_shear]
  have hginv : ∀ (y : Cn n) (t : ℝ), g (y + t • S.e) = g y := fun y t => by
    simp only [hg, S.fderiv_h_add_smul]
  have hge : ∀ y, fderiv ℝ g y S.e = 0 := fderiv_apply_eq_zero_of_invariant hgd hginv
  have hgb : ∀ x, ‖g x‖ ≤ (1 + K) * ‖v‖ := fun x => by
    simp only [hg, Complex.norm_real, Real.norm_eq_abs]
    exact S.abs_fderiv_h_le hK x v
  set ψ : Cn n → ℂ := φ ∘ Φ.symm with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp S.contDiff_shear_symm
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph Φ.symm
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hψU : tsupport ψ ⊆ U := by
    intro y hy
    rw [hψdef, tsupport_comp_eq_preimage] at hy
    have := hφU hy
    simpa using this
  have hφψ : ∀ x, φ x = ψ (Φ x) := fun x => by simp [hψdef]
  have hgψ : ContDiff ℝ ∞ (fun y => g y * ψ y) := hgc.mul hψ
  have hgψc : HasCompactSupport (fun y => g y * ψ y) := hψc.mul_left
  have hgψU : tsupport (fun y => g y * ψ y) ⊆ U :=
    (tsupport_mul_subset_right (f := g) (g := ψ)).trans hψU
  have hψ1 : ∀ u : Cn n, Continuous fun y => fderiv ℝ ψ y u := fun u =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ1c : ∀ u : Cn n, HasCompactSupport fun y => fderiv ℝ ψ y u := fun u =>
    (hψc.fderiv ℝ).comp_left (g := fun L : Cn n →L[ℝ] ℂ => L u) (by simp)
  have hdφ : ∀ x, fderiv ℝ φ x v = fderiv ℝ ψ (Φ x) v - g x * fderiv ℝ ψ (Φ x) S.e := by
    intro x
    have hφeq : φ = ψ ∘ Φ := funext hφψ
    rw [hφeq, fderiv_comp x (hψd _) (S.hasFDerivAt_shear x).differentiableAt,
      ContinuousLinearMap.comp_apply, S.fderiv_shear_apply, map_sub, map_smul,
      Complex.real_smul]
  set A : Cn n → ℂ := fun y => (w : Cn n → ℂ) y * fderiv ℝ ψ y v with hA
  set B : Cn n → ℂ := fun y => (w : Cn n → ℂ) y * fderiv ℝ (fun z => g z * ψ z) y S.e
    with hB
  have hBe : ∀ y, B y = (w : Cn n → ℂ) y * (g y * fderiv ℝ ψ y S.e) := fun y => by
    simp only [hB]
    congr 1
    have e := fderiv_fun_mul (𝕜 := ℝ) (hgd y) (hψd y)
    rw [e]
    simp [smul_eq_mul, hge y]
  have hAi : Integrable A volume := integrable_l2_mul_cc w (hψ1 v) (hψ1c v)
  have hBi : Integrable B volume := by
    have : B = fun y => (w : Cn n → ℂ) y * (g y * fderiv ℝ ψ y S.e) := funext hBe
    rw [this]
    exact integrable_l2_mul_cc w (hgd.continuous.mul (hψ1 S.e)) (hψ1c S.e).mul_left
  have hAΦ : Integrable (fun x => A (Φ x)) volume := (hmp.integrable_comp_emb hemb).mpr hAi
  have hBΦ : Integrable (fun x => B (Φ x)) volume := (hmp.integrable_comp_emb hemb).mpr hBi
  have hL : ∫ x, ((S.pull w : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x v =
      -(∫ y, (Fv : Cn n → ℂ) y * ψ y) + ∫ y, (Fe : Cn n → ℂ) y * (g y * ψ y) := by
    have e1 : ∫ x, ((S.pull w : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x v =
        ∫ x, (A (Φ x) - B (Φ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_compL2 hmp w] with x hx
      have hx' : ((S.pull w : L2Fn n) : Cn n → ℂ) x = (w : Cn n → ℂ) (Φ x) := hx
      rw [hx', hdφ, hBe, hA, hgΦ]
      ring
    rw [e1, integral_sub hAΦ hBΦ, hmp.integral_comp hemb A, hmp.integral_comp hemb B]
    rw [hv ψ hψ hψc hψU, he _ hgψ hgψc hgψU]
    ring
  have hR : ∫ x, ((S.pull Fv - mulFn g (S.pull Fe) : L2Fn n) : Cn n → ℂ) x * φ x =
      (∫ y, (Fv : Cn n → ℂ) y * ψ y) - ∫ y, (Fe : Cn n → ℂ) y * (g y * ψ y) := by
    have i1 : Integrable (fun y => (Fv : Cn n → ℂ) y * ψ y) volume :=
      integrable_l2_mul_cc Fv hψ.continuous hψc
    have i2 : Integrable (fun y => (Fe : Cn n → ℂ) y * (g y * ψ y)) volume :=
      integrable_l2_mul_cc Fe hgψ.continuous hgψc
    have i1' : Integrable (fun x => (Fv : Cn n → ℂ) (Φ x) * ψ (Φ x)) volume :=
      (hmp.integrable_comp_emb hemb).mpr i1
    have i2' : Integrable (fun x => (Fe : Cn n → ℂ) (Φ x) * (g (Φ x) * ψ (Φ x))) volume :=
      (hmp.integrable_comp_emb hemb).mpr i2
    have c1 : ∫ y, (Fv : Cn n → ℂ) y * ψ y = ∫ x, (Fv : Cn n → ℂ) (Φ x) * ψ (Φ x) :=
      (hmp.integral_comp hemb (fun y => (Fv : Cn n → ℂ) y * ψ y)).symm
    have c2 : ∫ y, (Fe : Cn n → ℂ) y * (g y * ψ y) =
        ∫ x, (Fe : Cn n → ℂ) (Φ x) * (g (Φ x) * ψ (Φ x)) :=
      (hmp.integral_comp hemb (fun y => (Fe : Cn n → ℂ) y * (g y * ψ y))).symm
    rw [c1, c2, ← integral_sub i1' i2']
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (S.pull Fv) (mulFn g (S.pull Fe)), coeFn_compL2 hmp Fv,
      coeFn_compL2 hmp Fe, coeFn_mulFn hgd.continuous hgb (S.pull Fe)] with x h1 h2 h3 h4
    have h2' : ((S.pull Fv : L2Fn n) : Cn n → ℂ) x = (Fv : Cn n → ℂ) (Φ x) := h2
    have h3' : ((S.pull Fe : L2Fn n) : Cn n → ℂ) x = (Fe : Cn n → ℂ) (Φ x) := h3
    rw [h1, Pi.sub_apply, h4, h2', h3', hφψ, hgΦ]
    ring
  rw [hL, hR]
  ring

/-- Step 4b.iii (tangential cutoff limit): if `G` vanishes on `{⟨y,e⟩ > b}` and `∂_v G = D`
on `H = {⟨y,e⟩ < b}` with `v ⊥ e`, then `∂_v G = 1_H D` on all of `ℂⁿ`. The normal cutoff
`η((k+1)(⟨y,e⟩ - b))` has zero derivative along `v`, so no boundary term appears. -/
private lemma tan_identity_extend {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) {v : Cn n}
    (hv : inner ℝ v e = 0) (G D : L2Fn n)
    (hG : (G : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0)
    (hD : WDOn (slab e (Set.Iio b)) v G D)
    (ψ : Cn n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x, (G : Cn n → ℂ) x * fderiv ℝ ψ x v =
      -∫ x, ((slabIndL2 e b D : L2Fn n) : Cn n → ℂ) x * ψ x := by
  set ℓ : Cn n →L[ℝ] ℝ := innerSL ℝ e with hℓ
  have hℓy : ∀ y, ℓ y = inner ℝ y e := fun y => by
    rw [hℓ, innerSL_apply_apply, real_inner_comm]
  have hℓv : ℓ v = 0 := by rw [hℓy]; exact hv
  have hG' := ae_eq_zero_of_ge he b hG
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  let c : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hc0 : ∀ k, 0 < c k := fun k => by positivity
  let Θ : ℕ → Cn n → ℂ := fun k y => ((k25eta (c k * (ℓ y - b)) : ℝ) : ℂ)
  have hΘs : ∀ k, ContDiff ℝ ∞ (Θ k) := fun k =>
    Complex.ofRealCLM.contDiff.comp
      (k25eta_contDiff.comp (contDiff_const.mul (ℓ.contDiff.sub contDiff_const)))
  have hΘfd : ∀ k y w, fderiv ℝ (Θ k) y w =
      ((deriv k25eta (c k * (ℓ y - b)) * (c k * ℓ w) : ℝ) : ℂ) := by
    intro k y w
    have h1 : HasDerivAt k25eta (deriv k25eta (c k * (ℓ y - b))) (c k * (ℓ y - b)) :=
      ((k25eta_contDiff.differentiable (by simp)) _).hasDerivAt
    have h2 : HasFDerivAt (fun y : Cn n => c k * (ℓ y - b)) (c k • ℓ) y :=
      (ℓ.hasFDerivAt.sub_const b).const_mul (c k)
    have h3 := (Complex.ofRealCLM.hasFDerivAt (x := k25eta (c k * (ℓ y - b)))).comp y
      (h1.comp_hasFDerivAt y h2)
    rw [show Θ k = Complex.ofRealCLM ∘ (k25eta ∘ fun y : Cn n => c k * (ℓ y - b)) from rfl,
      h3.fderiv]
    simp [smul_eq_mul]
  have hΘ1 : ∀ k y, ‖Θ k y‖ ≤ 1 := fun k y => by
    simp only [Θ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (k25eta_nonneg _)]
    exact k25eta_le_one _
  let ind : Cn n → ℂ := fun y => if inner ℝ y e < b then 1 else 0
  have hev : ∀ y, ∀ᶠ k in atTop, Θ k y = ind y := by
    intro y
    by_cases hy : inner ℝ y e < b
    · have hd : 0 < b - ℓ y := by rw [hℓy]; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (b - ℓ y))
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : 2 / (b - ℓ y) < c k := by
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        simp only [c]
        linarith
      have ht : c k * (ℓ y - b) < -2 := by
        rw [div_lt_iff₀ hd] at hk'
        nlinarith
      simp only [Θ, ind, if_pos hy, k25eta_eq_one ht.le, Complex.ofReal_one]
    · refine Filter.Eventually.of_forall fun k => ?_
      have h0 : 0 ≤ ℓ y - b := by rw [hℓy]; linarith [not_lt.1 hy]
      have ht : -1 < c k * (ℓ y - b) := by nlinarith [hc0 k]
      simp only [Θ, ind, if_neg hy, k25eta_eq_zero ht.le, Complex.ofReal_zero]
  let φ : ℕ → Cn n → ℂ := fun k y => Θ k y * ψ y
  have hφs : ∀ k, ContDiff ℝ ∞ (φ k) := fun k => (hΘs k).mul hψ
  have hφfd : ∀ k y w, fderiv ℝ (φ k) y w =
      Θ k y * fderiv ℝ ψ y w + ψ y * fderiv ℝ (Θ k) y w := fun k y w => by
    have e' := fderiv_fun_mul (𝕜 := ℝ)
      (((hΘs k).differentiable (by simp)).differentiableAt (x := y)) (hψd y)
    change fderiv ℝ (fun y => Θ k y * ψ y) y w = _
    rw [e']
    simp [smul_eq_mul]
  have hφtest : ∀ k, CConvexGromov.IsTestFn (slab e (Set.Iio b)) (φ k) := by
    intro k
    refine ⟨hφs k, hψc.mul_left, ?_⟩
    have hsupp : Function.support (φ k) ⊆ {y | ℓ y ≤ b - 1 / c k} := by
      intro y hy
      by_contra hcon
      simp only [Set.mem_setOf_eq, not_le] at hcon
      apply hy
      have hck : c k * (1 / c k) = 1 := by rw [mul_one_div, div_self (hc0 k).ne']
      have ht : -1 ≤ c k * (ℓ y - b) := by nlinarith [hc0 k]
      simp only [φ, Θ, k25eta_eq_zero ht, Complex.ofReal_zero, zero_mul]
    refine (closure_minimal hsupp (isClosed_le ℓ.continuous continuous_const)).trans ?_
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    show inner ℝ y e < b
    rw [← hℓy]
    have : 0 < 1 / c k := by have := hc0 k; positivity
    linarith
  have key : ∀ k, ∫ x, (G : Cn n → ℂ) x * fderiv ℝ (φ k) x v =
      -∫ x, (D : Cn n → ℂ) x * φ k x :=
    fun k => hD (φ k) (hφtest k).1 (hφtest k).2.1 (hφtest k).2.2
  have hcd : ∀ w, Continuous (fun y => fderiv ℝ ψ y w) := fun w =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcdc : ∀ w, HasCompactSupport (fun y => fderiv ℝ ψ y w) := fun w =>
    hψc.fderiv_apply (𝕜 := ℝ) w
  have hφv : ∀ k y, fderiv ℝ (φ k) y v = Θ k y * fderiv ℝ ψ y v := fun k y => by
    rw [hφfd, hΘfd, hℓv]
    simp
  have T_G : Tendsto (fun k => ∫ x, (G : Cn n → ℂ) x * fderiv ℝ (φ k) x v) atTop
      (𝓝 (∫ x, (G : Cn n → ℂ) x * fderiv ℝ ψ x v)) := by
    have T : Tendsto (fun k => ∫ x, (G : Cn n → ℂ) x * fderiv ℝ (φ k) x v) atTop
        (𝓝 (∫ x, (G : Cn n → ℂ) x * (ind x * fderiv ℝ ψ x v))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun y => ‖(G : Cn n → ℂ) y‖ * ‖fderiv ℝ ψ y v‖)
        (fun k => ?_) ?_ (fun k => ?_) ?_
      · exact (Lp.aestronglyMeasurable _).mul
          ((((hφs k).continuous_fderiv (by simp)).clm_apply
            continuous_const).aestronglyMeasurable)
      · exact (integrable_l2Fn_mul_compactSupport _ (hcd _) (hcdc _)).norm.congr
          (Filter.Eventually.of_forall fun y => norm_mul _ _)
      · refine Filter.Eventually.of_forall fun y => ?_
        rw [hφv, norm_mul, norm_mul]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (hΘ1 k y)
      · refine Filter.Eventually.of_forall fun y => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev y] with k hk
        rw [hφv, hk]
    have hlim : ∫ x, (G : Cn n → ℂ) x * (ind x * fderiv ℝ ψ x v) =
        ∫ x, (G : Cn n → ℂ) x * fderiv ℝ ψ x v := by
      refine integral_congr_ae (hG'.mono fun y hy => ?_)
      by_cases h : inner ℝ y e < b
      · simp only [ind, if_pos h, one_mul]
      · simp only [ind, if_neg h, hy (not_lt.1 h), zero_mul]
    rwa [hlim] at T
  have T_D : Tendsto (fun k => ∫ x, (D : Cn n → ℂ) x * φ k x) atTop
      (𝓝 (∫ x, (D : Cn n → ℂ) x * (ind x * ψ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖(D : Cn n → ℂ) y‖ * ‖ψ y‖) (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact (Lp.aestronglyMeasurable D).mul (hφs k).continuous.aestronglyMeasurable
    · exact (integrable_l2Fn_mul_compactSupport D hψ.continuous hψc).norm.congr
        (Filter.Eventually.of_forall fun y => norm_mul _ _)
    · refine Filter.Eventually.of_forall fun y => ?_
      simp only [φ, norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (hΘ1 k y)
    · refine Filter.Eventually.of_forall fun y => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev y] with k hk
      simp only [φ, hk]
  have hlimD : ∫ x, (D : Cn n → ℂ) x * (ind x * ψ x) =
      ∫ x, ((slabIndL2 e b D : L2Fn n) : Cn n → ℂ) x * ψ x := by
    refine integral_congr_ae ((coeFn_slabIndL2 e b D).mono fun y hy => ?_)
    simp only [hy]
    by_cases h : inner ℝ y e < b
    · have hm : y ∈ slab e (Set.Iio b) := h
      simp only [ind, if_pos h, Set.indicator_of_mem hm, one_mul]
    · have hm : y ∉ slab e (Set.Iio b) := h
      simp only [ind, if_neg h, Set.indicator_of_notMem hm, zero_mul, mul_zero]
  rw [hlimD] at T_D
  exact tendsto_nhds_unique (T_G.congr key) T_D.neg

/-- Step 4b.iv: the even reflection has a global tangential weak derivative. -/
private lemma isWeakDeriv_even_tan {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) {v : Cn n}
    (hv : inner ℝ v e = 0) (G D : L2Fn n)
    (hG : (G : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0)
    (hD : WDOn (slab e (Set.Iio b)) v G D) :
    IsWeakDeriv v (G + compL2 (halfReflect e b) G)
      (slabIndL2 e b D + compL2 (halfReflect e b) (slabIndL2 e b D)) := by
  intro φ hφ hφc
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφR : ContDiff ℝ ∞ (fun y => φ (halfReflect e b y)) := hφ.comp (contDiff_halfReflect e b)
  have hφRc : HasCompactSupport (fun y => φ (halfReflect e b y)) :=
    hφc.comp_homeomorph (halfReflectHomeo he b)
  have hcd : Continuous (fun y => fderiv ℝ φ y v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcdc : HasCompactSupport (fun y => fderiv ℝ φ y v) := hφc.fderiv_apply (𝕜 := ℝ) v
  have hdR : ∀ y, fderiv ℝ (fun x => φ (halfReflect e b x)) y v =
      fderiv ℝ φ (halfReflect e b y) v := fun y => by
    rw [fderiv_comp_halfReflect he b hφd, reflLin_of_perp he hv]
  have h1 := tan_identity_extend he b hv G D hG hD φ hφ hφc
  have h2 := tan_identity_extend he b hv G D hG hD _ hφR hφRc
  simp_rw [hdR] at h2
  rw [integral_l2_add_mul G _ hcd hcdc, integral_compL2_halfReflect_mul he b, h1, h2,
    integral_l2_add_mul _ _ hφ.continuous hφc, integral_compL2_halfReflect_mul he b]
  ring

/-- Step 4b.v: the even reflection has a global normal weak derivative (`weak_identity_reflected`
with `m = 0`). -/
private lemma isWeakDeriv_even_normal {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (G D : L2Fn n)
    (hG : (G : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0)
    (hD : WDOn (slab e (Set.Iio b)) e G D) :
    IsWeakDeriv e (G + compL2 (halfReflect e b) G)
      (slabIndL2 e b D - compL2 (halfReflect e b) (slabIndL2 e b D)) := by
  intro φ hφ hφc
  have := weak_identity_reflected he b (m := 0) Fin.elim0 (fun j => j.elim0) G D Fin.elim0 hG
    (fun j => j.elim0) (fun φ hφ => by simpa using hD φ hφ.1 hφ.2.1 hφ.2.2) φ hφ hφc
  simpa using this

/-- Step 4b.vi: weak derivatives along `e` and along every `v ⊥ e` give finite `H¹` norm. -/
private lemma sobolevNormSqFn_one_lt_top_of_dirs {e : Cn n} (he : ‖e‖ = 1) {U : L2Fn n}
    (hN : ∃ F, IsWeakDeriv e U F) (hT : ∀ v : Cn n, inner ℝ v e = 0 → ∃ F, IsWeakDeriv v U F) :
    CConvexGromov.sobolevNormSqFn 1 0 U < ⊤ := by
  have hall : ∀ u : Cn n, ∃ F, IsWeakDeriv u U F := by
    intro u
    obtain ⟨Fn, hFn⟩ := hN
    have hperp : inner ℝ (u - inner ℝ u e • e) e = 0 := by
      rw [inner_sub_left, real_inner_smul_left, k25_inner_self he, mul_one, sub_self]
    obtain ⟨Ft, hFt⟩ := hT _ hperp
    have h := (hFn.smul_dir (inner ℝ u e)).add_dir hFt
    rw [add_sub_cancel] at h
    exact ⟨_, h⟩
  let b := stdOrthonormalBasis ℝ (Cn n)
  choose F hF using fun i => hall (b i)
  exact (sobolevNormSqFn_one_le_of_isWeakDeriv b hF).trans_lt ENNReal.ofReal_lt_top

/-- Step 4b (boundary pieces in a flat chart). With `Φ = S.shear`, `e = S.e`, `b = ⟨p, e⟩`,
`H = slab e (Iio b)`, `w = 1_Ω ψ f ∈ L²(ℂⁿ)`:
1. `w` has local weak derivatives on `Ω ∪ (tsupport ψ)ᶜ` (`wdOn_localized`), so `G := S.push w`
   has local weak derivatives on `H` in every direction (`wdOn_pull` for `S.neg`, chart property).
2. `G` vanishes on `slab e (Ioi b)` (chart property, `tsupport ψ ⊆ B(p, r)`).
3. The even reflection `Gᵉ = G + G ∘ R` has global weak derivatives: along `e` by
   `weak_identity_reflected` (`m = 0`), along `v ⊥ e` by the normal cutoff limit
   `tan_identity_extend`; hence `Gᵉ ∈ H¹` (`sobolevNormSqFn_one_le_of_isWeakDeriv`).
4. `S.pull Gᵉ ∈ H¹` (`sobolevNormSqFn_one_pull_le`), `= w` a.e. on `Φ⁻¹ H ⊇ Ω ∩ B(p, r)`.
5. cutoff `θ = 1` on `tsupport ψ`, `tsupport θ ⊆ B(p, r)`: `θ · S.pull Gᵉ ∈ H¹`
   (`memHs_mul_testFn`) and `= ψ f` a.e. on `Ω`. -/
private lemma locMemH1On_of_flat_chart {Ω : Set (Cn n)} (hΩo : IsOpen Ω) {f : Cn n → ℂ}
    (hf : HasWeakGradOn Ω f) (S : CConvexGromov.Standard.KohnNirenberg.ShearData n)
    {p : Cn n} {r : ℝ}
    (hchart : ∀ x ∈ Metric.ball p r, (x ∈ Ω ↔ inner ℝ (S.shear x) S.e < inner ℝ p S.e)) :
    LocMemH1On Ω (Metric.ball p r) f := by
  intro ψ hψ hψc hψU
  classical
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  set b : ℝ := inner ℝ p S.e with hb
  have hw : MemLp (Ω.indicator (fun z => ψ z * f z)) 2 volume :=
    (memLp_indicator_iff_restrict hΩm).mpr (memLp_mul_of_cont hf.1 hψ.continuous hψc)
  set w : L2Fn n := hw.toLp _ with hwdef
  choose Fx hFx using wdOn_localized hΩm hf hψ hψc hw
  have hmpS := S.k11_measurePreserving_shear
  have hmpN := S.neg.k11_measurePreserving_shear
  have hmpSi := S.k11_measurePreserving_shear_symm
  obtain ⟨KN, hKN, -⟩ := S.neg.k11_lipschitz
  set G : L2Fn n := S.push w with hGdef
  -- (1) the half space `H` lies in the region where the localized identity holds
  have hHU : slab S.e (Set.Iio b) ⊆ S.neg.shear ⁻¹' (Ω ∪ (tsupport ψ)ᶜ) := by
    intro y hy
    have hy' : inner ℝ y S.e < b := hy
    have hNy : S.neg.shear y = S.shear.symm y := congrFun S.neg_shear_eq y
    show S.neg.shear y ∈ Ω ∪ (tsupport ψ)ᶜ
    rw [hNy]
    by_cases hx : S.shear.symm y ∈ tsupport ψ
    · left
      have := (hchart _ (hψU hx)).mpr
      rw [Homeomorph.apply_symm_apply] at this
      exact this hy'
    · right
      exact hx
  -- (2) local weak derivatives of `G` on `H` in every direction
  have hGloc : ∀ u : Cn n, ∃ D : L2Fn n, WDOn (slab S.e (Set.Iio b)) u G D := by
    intro u
    have h := (wdOn_pull S.neg hmpN hKN u (hFx u) (hFx S.e)).mono hHU
    rw [← S.push_eq_neg_pull] at h
    exact ⟨_, h⟩
  -- (3) `G` vanishes beyond the hyperplane
  have hGw : ∀ᵐ y ∂volume,
      (G : Cn n → ℂ) y = Ω.indicator (fun z => ψ z * f z) (S.shear.symm y) := by
    filter_upwards [coeFn_compL2 hmpSi w,
      hmpSi.quasiMeasurePreserving.ae_eq_comp hw.coeFn_toLp] with y h1 h2
    exact h1.trans h2
  have hG0 : (G : Cn n → ℂ) =ᵐ[volume.restrict (slab S.e (Set.Ioi b))] 0 := by
    refine (ae_restrict_iff' (k25_measurableSet_slab S.e measurableSet_Ioi)).2 ?_
    filter_upwards [hGw] with y hy1 hy
    rw [hy1, Pi.zero_apply]
    have hy' : b < inner ℝ y S.e := hy
    by_cases hψx : ψ (S.shear.symm y) = 0
    · exact Set.indicator_apply_eq_zero.mpr fun _ => by simp only [hψx, zero_mul]
    · have hx : S.shear.symm y ∈ tsupport ψ := subset_tsupport _ hψx
      have hnot : S.shear.symm y ∉ Ω := by
        intro hxΩ
        have := (hchart _ (hψU hx)).mp hxΩ
        rw [Homeomorph.apply_symm_apply] at this
        linarith
      exact Set.indicator_of_notMem hnot _
  -- (4) the even reflection lies in `H¹`
  set E : L2Fn n := G + compL2 (halfReflect S.e b) G with hEdef
  have hfin : CConvexGromov.sobolevNormSqFn 1 0 E < ⊤ := by
    refine sobolevNormSqFn_one_lt_top_of_dirs S.norm_e ?_ ?_
    · obtain ⟨D, hD⟩ := hGloc S.e
      exact ⟨_, isWeakDeriv_even_normal S.norm_e b G D hG0 hD⟩
    · intro v hv
      obtain ⟨D, hD⟩ := hGloc v
      exact ⟨_, isWeakDeriv_even_tan S.norm_e b hv G D hG0 hD⟩
  -- (5) pull back by the shear
  obtain ⟨K, hK, -⟩ := S.k11_lipschitz
  obtain ⟨C, -, hpull⟩ := sobolevNormSqFn_one_pull_le S hmpS hK
  have hfin' : CConvexGromov.sobolevNormSqFn 1 0 (S.pull E) < ⊤ :=
    (hpull E).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin)
  have hmem : W9KohnNirenberg.MemHs 1 ((S.pull E : L2Fn n) : Cn n → ℂ) :=
    (W9KohnNirenberg.memHs_iff_cc_sobolevNormSqFn_lt_top 1 _).mpr
      ⟨Lp.memLp _, by rwa [Lp.toLp_coeFn]⟩
  -- (6) cut off near `tsupport ψ`
  obtain ⟨θ, hθ, hθ1⟩ := exists_isTestFn_eq_one hψc Metric.isOpen_ball hψU
  have hmemθ := Catlin.Standard.FourierSobolev.KN.ChartSobolev.memHs_mul_testFn
    (by norm_num : (0 : ℝ) ≤ 1) hθ.1 hθ.2.1 hmem
  refine ⟨_, hmemθ, ?_⟩
  have hRm := measurePreserving_halfReflect S.norm_e b
  have hE1 : ∀ᵐ y ∂volume, (E : Cn n → ℂ) y =
      (G : Cn n → ℂ) y + (G : Cn n → ℂ) (halfReflect S.e b y) := by
    filter_upwards [Lp.coeFn_add G (compL2 (halfReflect S.e b) G),
      coeFn_compL2_halfReflect S.norm_e b G] with y h1 h2
    rw [h1, Pi.add_apply, h2, Function.comp_apply]
  have hG0' : ∀ᵐ y ∂volume, inner ℝ y S.e < b →
      (G : Cn n → ℂ) (halfReflect S.e b y) = 0 := by
    have h0 := (ae_restrict_iff' (k25_measurableSet_slab S.e (measurableSet_Ioi (a := b)))).1 hG0
    filter_upwards [hRm.quasiMeasurePreserving.tendsto_ae.eventually h0] with y hy hlt
    apply hy
    show b < inner ℝ (halfReflect S.e b y) S.e
    rw [inner_halfReflect S.norm_e]
    linarith
  have hX : ∀ᵐ x ∂volume, (S.pull E : Cn n → ℂ) x = (E : Cn n → ℂ) (S.shear x) := by
    filter_upwards [coeFn_compL2 hmpS E] with x hx
    exact hx
  have hX1 := hmpS.quasiMeasurePreserving.tendsto_ae.eventually hE1
  have hX2 := hmpS.quasiMeasurePreserving.tendsto_ae.eventually hG0'
  have hX3 := hmpS.quasiMeasurePreserving.tendsto_ae.eventually hGw
  filter_upwards [ae_restrict_mem hΩm, ae_restrict_of_ae hX, ae_restrict_of_ae hX1,
    ae_restrict_of_ae hX2, ae_restrict_of_ae hX3] with x hxΩ h0 h1 h2 h3
  have hθψ : θ x * ψ x = ψ x := by
    by_cases hx : x ∈ tsupport ψ
    · rw [hθ1 x hx, one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  by_cases hxb : x ∈ Metric.ball p r
  · have hlt : inner ℝ (S.shear x) S.e < b := (hchart x hxb).mp hxΩ
    rw [h0, h1, h2 hlt, add_zero, h3, Homeomorph.symm_apply_apply, Set.indicator_of_mem hxΩ,
      ← mul_assoc, hθψ]
  · have hθx : θ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxb (hθ.2.2 h))
    have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxb (hψU h))
    rw [hθx, hψx]
    simp

end FlatChart

/-- Step 4 (boundary pieces): near each boundary point, `ψ f ∈ H¹(Ω)` for every cutoff `ψ`
supported in a small ball (graph chart, shear, even reflection, pull back). -/
private lemma locMemH1On_boundary {Ω : Set (Cn n)} (hΩo : IsOpen Ω)
    (hΩs : CConvexGromov.HasSmoothBoundary Ω) {f : Cn n → ℂ} (hf : HasWeakGradOn Ω f)
    {p : Cn n} (hp : p ∈ frontier Ω) :
    ∃ r : ℝ, 0 < r ∧ LocMemH1On Ω (Metric.ball p r) f := by
  obtain ⟨S, r, hr, hchart⟩ := exists_flat_chart hΩs hp
  exact ⟨r, hr, locMemH1On_of_flat_chart hΩo hf S hchart⟩

/-- Step 5 (gluing): a finite partition of unity over the compact boundary. -/
private lemma memHsOn_of_loc {Ω : Set (Cn n)} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {f : Cn n → ℂ} (hint : LocMemH1On Ω Ω f)
    (hbd : ∀ p ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧ LocMemH1On Ω (Metric.ball p r) f) :
    W9KohnNirenberg.MemHsOn Ω 1 f := by
  classical
  have hfr : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hΩb.closure.subset frontier_subset_closure)
  choose! r hr hloc using hbd
  obtain ⟨t, ht, hcov⟩ := hfr.elim_nhds_subcover (fun p => Metric.ball p (r p / 2))
    (fun p hp => Metric.ball_mem_nhds p (half_pos (hr p hp)))
  obtain ⟨χ, π, hχ, hπ, hsum, hzero⟩ :=
    CConvexGromov.Standard.KohnNirenberg.exists_bump_family t r (fun p hp => hr p (ht p hp))
  let K : Set (Cn n) := closure Ω \ ⋃ p ∈ t, Metric.ball p (r p / 2)
  have hK : IsCompact K :=
    Metric.isCompact_of_isClosed_isBounded
      (isClosed_closure.sdiff (isOpen_biUnion fun _ _ => Metric.isOpen_ball))
      (hΩb.closure.subset Set.diff_subset)
  have hKΩ : K ⊆ Ω := by
    intro x ⟨hxc, hxn⟩
    by_contra hxΩ
    have hxf : x ∈ frontier Ω := ⟨hxc, by rwa [hΩo.interior_eq]⟩
    exact hxn (hcov hxf)
  obtain ⟨θ, hθ, hθ1⟩ := CConvexGromov.Standard.KohnNirenberg.exists_isTestFn_eq_one hK hΩo hKΩ
  have hθπ := CConvexGromov.Standard.KohnNirenberg.isTestFn_mul_contDiff hθ hπ
  have h0 : W9KohnNirenberg.MemHsOn Ω 1 (fun z => (θ z * π z) * f z) :=
    hint _ hθπ.1 hθπ.2.1 hθπ.2.2
  have hS : ∀ s ⊆ t, W9KohnNirenberg.MemHsOn Ω 1 (fun z => ∑ p ∈ s, χ p z * f z) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      convert W9KohnNirenberg.memHsOn_zero Ω 1 using 1
      funext z
      simp
    | insert a s ha ih =>
      intro hs
      have hat : a ∈ t := hs (Finset.mem_insert_self a s)
      have hA : W9KohnNirenberg.MemHsOn Ω 1 (fun z => χ a z * f z) :=
        hloc a (ht a hat) (χ a) (hχ a hat).1 (hχ a hat).2.1 (hχ a hat).2.2
      have hB := ih ((Finset.subset_insert a s).trans hs)
      convert W9KohnNirenberg.memHsOn_add hA hB using 1
      funext z
      simp [Finset.sum_insert ha]
  have htot := W9KohnNirenberg.memHsOn_add h0 (hS t le_rfl)
  refine (W9KohnNirenberg.memHsOn_congr_ae ?_).mp htot
  filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
  have hθπx : θ x * π x = π x := by
    by_cases hxK : x ∈ K
    · rw [hθ1 x hxK, one_mul]
    · have hxu : x ∈ ⋃ p ∈ t, Metric.ball p (r p / 2) := by
        by_contra hn
        exact hxK ⟨subset_closure hx, hn⟩
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp hxu
      rw [hzero p hp x hxp, mul_zero]
  change θ x * π x * f x + ∑ p ∈ t, χ p x * f x = f x
  rw [hθπx, ← Finset.sum_mul, ← add_mul, hsum x, one_mul]

end H1MembershipHelpers

section H1Membership

/-- [sub-goal A2] `H¹`-graph closure of `SmoothDomQ` lies in `H¹(Ω)` in the restriction sense
`MemHsOn S.Ω 1` (bounded `H¹` extension across the smooth boundary `bΩ`). -/
theorem memHsOn_one_of_inSmoothH1Closure {n p q : ℕ} (S : C83.W9.Setting n)
    {a : PQForm n p q} (ha : InSmoothH1Closure S p q a) (I : MultiIdx n p) (J : MultiIdx n q) :
    W9KohnNirenberg.MemHsOn S.Ω 1 (PQForm.coeff a I J) := by
  have hf := hasWeakGradOn_coeff S ha I J
  have hΩb : Bornology.IsBounded S.Ω := (Metric.isBounded_ball).subset S.Ω_sub_ball
  exact memHsOn_of_loc S.isOpen_Ω hΩb (locMemH1On_interior S.isOpen_Ω.measurableSet hf)
    (fun p hp => locMemH1On_boundary S.isOpen_Ω S.hasSmoothBoundary_Ω hf hp)

end H1Membership

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

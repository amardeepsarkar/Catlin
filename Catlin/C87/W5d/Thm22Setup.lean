import Mathlib
import Catlin.C87.W5a.LeviPseudoconvexOn
import Catlin.C87.W5a.SubellipticEstimate
import Catlin.C87.W5b.StandingChart
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5c.Dyadic
import Catlin.C87.W5d.OneSidedC2

/-!
# Catlin.C87.W5d.Thm22Setup

Standing setup, nested neighbourhoods, smooth spatial cutoffs, dyadic frequency threshold,
truncated operators, localized form pieces `v_k`, and thin-strip `L²` integrals `J_k` for the proof
of Theorem 2.2 (Convention 18.7, `pde:conv:W5-thm22-setup`, Catlin 1987, §2, pp. 136–139):
* `thm22MinK0 δ₁`: minimal `k₀ ∈ ℕ` with `2^{-k₀} < δ₁` (`0` for `δ₁ ≤ 0` or `δ₁ > 1`).
* `exists_contDiff_cutoff_of_isCompact`: axiom-free smooth Urysohn construction on any
  finite-dimensional real normed space (`K ⊆ U` compact-in-open `⟹ χ ∈ C_c^∞(U)` with `0 ≤ χ ≤ 1`
  and `χ = 1` on `K`).
* `halfSpaceStrip`, `stripNormSqENN`, `stripNormSqReal`, `stripNormSqArrayENN`,
  `stripNormSqArrayReal`: thin-strip integrals `J_k(F) = ∫_{ℝ^d} ∫_{-2^{-k}}^0 |F|² dr dx` and
  `(I, J)`-summed array counterparts, with `J_k(F) ≤ ‖F‖_{fl}²`, open/closed-strip equivalence, and
  Tonelli iterated-integral identity.
* `thm22Setup` (`[pde:conv:W5-thm22-setup]`): bundled data structure for items (1)–(4) of
  Convention 18.7 (`𝒱_* = (W, V_*, Φ, L)`, `V₀, V₁`, `𝒱₁, 𝒱'`, `K₀`, `κ_min, κ_max`, `O₁`,
  `η, χ₀, χ̃`, `dyadicCutoff`, `k₀`), together with `tildeXCoeff` / `tildeXApply` / `chartFieldApply`,
  `cutoffChart` / `cutoffAmbient` (`T̃₀, S̃₀`), localized pieces `v k u` (`v_k`), `J_ENN` / `J`, and
  `B u = B_{𝒱_*}(u)`.
* `thm22Setup.ofBoundaryChart`: zero-axiom constructive builder producing `thm22Setup` from any
  admissible boundary chart `chart₀` with `chart₀.W ⊆ V`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.C87

/-! ## 1. Minimal dyadic threshold `k₀` and axiom-free finite-dimensional smooth Urysohn -/

section CutoffAndThresholdHelpers

/-- Minimal natural number `k₀ ∈ ℕ` such that `2^{-k₀} < δ₁` (`pde:conv:W5-thm22-setup` (4)).
Returns `0` when `δ₁ ≤ 0` (`sInf ∅ = 0`) or when `1 < δ₁`. -/
noncomputable def thm22MinK0 (δ₁ : ℝ) : ℕ :=
  sInf {k : ℕ | ((2 : ℝ) ^ k)⁻¹ < δ₁}

theorem thm22MinK0_of_nonpos {δ₁ : ℝ} (hδ₁ : δ₁ ≤ 0) : thm22MinK0 δ₁ = 0 := by
  have hemp : {k : ℕ | ((2 : ℝ) ^ k)⁻¹ < δ₁} = ∅ :=
    Set.eq_empty_of_forall_notMem fun k (hk : ((2 : ℝ) ^ k)⁻¹ < δ₁) =>
      not_lt_of_ge (hδ₁.trans (inv_nonneg.mpr (pow_nonneg (by norm_num) k))) hk
  simp [thm22MinK0, hemp]

theorem thm22MinK0_eq_zero_of_one_lt {δ₁ : ℝ} (hδ₁ : 1 < δ₁) : thm22MinK0 δ₁ = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  simpa using hδ₁

theorem exists_two_pow_inv_lt {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ∃ k : ℕ, ((2 : ℝ) ^ k)⁻¹ < δ₁ := by
  have ht : Filter.Tendsto (fun k : ℕ => ((2 : ℝ) ^ k)⁻¹) Filter.atTop (nhds (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  exact ((tendsto_order.mp ht).2 δ₁ hδ₁).exists

theorem isLeast_thm22MinK0 {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    IsLeast {k : ℕ | ((2 : ℝ) ^ k)⁻¹ < δ₁} (thm22MinK0 δ₁) :=
  ⟨Nat.sInf_mem (exists_two_pow_inv_lt hδ₁), fun _ hk => Nat.sInf_le hk⟩

theorem two_pow_inv_thm22MinK0_lt {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    ((2 : ℝ) ^ thm22MinK0 δ₁)⁻¹ < δ₁ :=
  (isLeast_thm22MinK0 hδ₁).1

theorem two_zpow_neg_thm22MinK0_lt {δ₁ : ℝ} (hδ₁ : 0 < δ₁) :
    (2 : ℝ) ^ (-(thm22MinK0 δ₁ : ℤ)) < δ₁ := by
  rw [zpow_neg, zpow_natCast]
  exact two_pow_inv_thm22MinK0_lt hδ₁

theorem le_two_pow_inv_of_lt_thm22MinK0 {δ₁ : ℝ} {k : ℕ}
    (hk : k < thm22MinK0 δ₁) :
    δ₁ ≤ ((2 : ℝ) ^ k)⁻¹ := by
  by_contra hlt
  exact Nat.not_le_of_gt hk (Nat.sInf_le (lt_of_not_ge hlt))

theorem mem_Ioo_of_thm22MinK0_le {δ₁ : ℝ} (hδ₁ : 0 < δ₁) {k : ℕ}
    (hk : thm22MinK0 δ₁ ≤ k) :
    ((2 : ℝ) ^ k)⁻¹ ∈ Set.Ioo (0 : ℝ) δ₁ := by
  refine ⟨by positivity, ?_⟩
  have hle : ((2 : ℝ) ^ k)⁻¹ ≤ ((2 : ℝ) ^ thm22MinK0 δ₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  exact hle.trans_lt (two_pow_inv_thm22MinK0_lt hδ₁)

/-- Axiom-free smooth Urysohn cutoff on any finite-dimensional real normed space: for compact
`K ⊆ U` (`U` open), there exists `χ : E → ℝ` with `ContDiff ℝ ∞ χ`, `HasCompactSupport χ`,
`tsupport χ ⊆ U`, `0 ≤ χ ≤ 1`, and `χ = 1` on `K`. -/
theorem exists_contDiff_cutoff_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : E → ℝ,
      ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧
      (∀ y : E, 0 ≤ χ y) ∧
      (∀ y : E, χ y ≤ 1) ∧
      (∀ y ∈ K, χ y = 1) := by
  classical
  have hpt : ∀ x : K, ∃ f : E → ℝ,
      tsupport f ⊆ U ∧ HasCompactSupport f ∧ ContDiff ℝ ∞ f ∧
        Set.range f ⊆ Set.Icc 0 1 ∧ f x.1 = 1 :=
    fun x => exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hU.mem_nhds (hKU x.2))
  choose f hf_tsupp hf_cs hf_sm hf_rng hf_one using hpt
  let O : K → Set E := fun x => {y : E | (3 / 4 : ℝ) < f x y}
  have hO_open : ∀ x : K, IsOpen (O x) := fun x =>
    isOpen_lt continuous_const (hf_sm x).continuous
  have hK_cov : K ⊆ ⋃ x : K, O x := by
    intro y hy
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ?_⟩
    change (3 / 4 : ℝ) < f ⟨y, hy⟩ y
    rw [hf_one ⟨y, hy⟩]
    norm_num
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover O hO_open hK_cov
  let sumF : E → ℝ := fun y => ∑ x ∈ s, f x y
  let χ : E → ℝ := fun y => Real.smoothTransition (2 * sumF y - 1 / 2)
  have hsum_sm : ContDiff ℝ ∞ sumF :=
    ContDiff.sum fun x _ => hf_sm x
  have hχ_sm : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul hsum_sm).sub contDiff_const)
  let C : Set E := ⋃ x ∈ s, tsupport (f x)
  have hC_comp : IsCompact C :=
    s.isCompact_biUnion fun x _ => hf_cs x
  have hC_closed : IsClosed C := hC_comp.isClosed
  have hC_sub_U : C ⊆ U := Set.iUnion₂_subset fun x _ => hf_tsupp x
  have hsupp_sub_C : Function.support χ ⊆ C := by
    intro y hy
    by_contra hnotC
    simp only [C, Set.mem_iUnion, exists_prop, not_exists, not_and] at hnotC
    have hsum0 : sumF y = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      exact image_eq_zero_of_notMem_tsupport (hnotC x hx)
    have hχ0 : χ y = 0 := by
      dsimp [χ]
      rw [hsum0]
      exact Real.smoothTransition.zero_of_nonpos (by norm_num)
    exact hy hχ0
  have htsupp_sub_C : tsupport χ ⊆ C := closure_minimal hsupp_sub_C hC_closed
  have hχ_cs : HasCompactSupport χ :=
    hC_comp.of_isClosed_subset isClosed_closure htsupp_sub_C
  refine ⟨χ, hχ_sm, hχ_cs, htsupp_sub_C.trans hC_sub_U,
    fun y => Real.smoothTransition.nonneg _,
    fun y => Real.smoothTransition.le_one _,
    fun y hyK => ?_⟩
  obtain ⟨x₀, hx₀s, hx₀O⟩ := Set.mem_iUnion₂.mp (hs_cov hyK)
  have hfx_nonneg : ∀ x : K, 0 ≤ f x y := fun x =>
    (hf_rng x (Set.mem_range_self y)).1
  have hle_sum : f x₀ y ≤ sumF y :=
    Finset.single_le_sum (fun x _ => hfx_nonneg x) hx₀s
  have hgt : (3 / 4 : ℝ) < f x₀ y := hx₀O
  dsimp [χ]
  exact Real.smoothTransition.one_of_one_le (by linarith)

end CutoffAndThresholdHelpers

/-! ## 2. Thin-strip `L²` integrals `J_k(F)` (`pde:conv:W5-thm22-setup`) -/

section StripNorms

/-- Closed thin strip `ℝ^d × [-δ, 0]` inside `H_-` (`pde:conv:W5-thm22-setup`). -/
def halfSpaceStrip (d : ℕ) (δ : ℝ) : Set (TangentialSpace d × ℝ) :=
  {y | -δ ≤ y.2 ∧ y.2 ≤ 0}

theorem halfSpaceStrip_eq_univ_prod (d : ℕ) (δ : ℝ) :
    halfSpaceStrip d δ = Set.univ ×ˢ Set.Icc (-δ) 0 := by
  ext ⟨x, r⟩
  simp [halfSpaceStrip]

theorem measurableSet_halfSpaceStrip (d : ℕ) (δ : ℝ) :
    MeasurableSet (halfSpaceStrip d δ) := by
  rw [halfSpaceStrip_eq_univ_prod]
  exact MeasurableSet.univ.prod measurableSet_Icc

theorem halfSpaceStrip_subset_closed (d : ℕ) (δ : ℝ) :
    halfSpaceStrip d δ ⊆ halfSpaceClosed d :=
  fun _ hy => hy.2

/-- Thin-strip `L²` squared integral `J_k(F) = ∫_{ℝ^d} ∫_{-2^{-k}}^0 |F|² dr dx ∈ [0, ∞]`
(`pde:conv:W5-thm22-setup`). -/
noncomputable def stripNormSqENN {d : ℕ} (k : ℕ) (F : TangentialSpace d × ℝ → ℂ) : ENNReal :=
  ∫⁻ y in halfSpaceStrip d (((2 : ℝ) ^ k)⁻¹), ENNReal.ofReal (‖F y‖ ^ 2)

/-- Real-valued companion `(stripNormSqENN k F).toReal`. -/
noncomputable def stripNormSqReal {d : ℕ} (k : ℕ) (F : TangentialSpace d × ℝ → ℂ) : ℝ :=
  (stripNormSqENN k F).toReal

/-- Summed thin-strip `L²` squared integral `∑'_{I,J} J_k(A_{I,J}) ∈ [0, ∞]` for a `(p,q)`
coefficient array (`pde:conv:W5-thm22-setup`). -/
noncomputable def stripNormSqArrayENN {n p q : ℕ} (k : ℕ)
    (A : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ) : ENNReal :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, stripNormSqENN k (A I J)

/-- Real-valued companion `∑'_{I,J} (stripNormSqENN k (A I J)).toReal`. -/
noncomputable def stripNormSqArrayReal {n p q : ℕ} (k : ℕ)
    (A : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ) : ℝ :=
  ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, stripNormSqReal k (A I J)

@[simp] theorem stripNormSqENN_zero {d : ℕ} (k : ℕ) :
    stripNormSqENN k (0 : TangentialSpace d × ℝ → ℂ) = 0 := by
  simp [stripNormSqENN]

@[simp] theorem stripNormSqReal_zero {d : ℕ} (k : ℕ) :
    stripNormSqReal k (0 : TangentialSpace d × ℝ → ℂ) = 0 := by
  simp [stripNormSqReal]

theorem stripNormSqReal_nonneg {d : ℕ} (k : ℕ) (F : TangentialSpace d × ℝ → ℂ) :
    0 ≤ stripNormSqReal k F :=
  ENNReal.toReal_nonneg

/-- `J_k(F) ≤ ‖F‖_{fl}²` (`pde:prop:W5-boundary` Step 11). -/
theorem stripNormSqENN_le_flatNormSqENN {d : ℕ} (k : ℕ) (F : TangentialSpace d × ℝ → ℂ) :
    stripNormSqENN k F ≤ flatNormSqENN F :=
  MeasureTheory.lintegral_mono_set (halfSpaceStrip_subset_closed d _)

theorem stripNormSqENN_anti {d : ℕ} {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (F : TangentialSpace d × ℝ → ℂ) :
    stripNormSqENN k₂ F ≤ stripNormSqENN k₁ F := by
  refine MeasureTheory.lintegral_mono_set fun y hy => ⟨?_, hy.2⟩
  have hle : ((2 : ℝ) ^ k₂)⁻¹ ≤ ((2 : ℝ) ^ k₁)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk)
  linarith [hy.1]

/-- Equivalence of `stripNormSqENN` over the closed strip `[-2^{-k}, 0]` and the open strip
`(-2^{-k}, 0)` (since `volume {-2^{-k}} = volume {0} = 0`). -/
theorem stripNormSqENN_eq_setLIntegral_Ioo {d : ℕ} (k : ℕ) (F : TangentialSpace d × ℝ → ℂ) :
    stripNormSqENN k F =
      ∫⁻ y in Set.univ ×ˢ Set.Ioo (-((2 : ℝ) ^ k)⁻¹) (0 : ℝ),
        ENNReal.ofReal (‖F y‖ ^ 2) := by
  unfold stripNormSqENN
  rw [halfSpaceStrip_eq_univ_prod]
  refine MeasureTheory.setLIntegral_congr (Filter.eventuallyEqSet_iff.mpr ?_)
  rw [MeasureTheory.ae_iff]
  let a : ℝ := -((2 : ℝ) ^ k)⁻¹
  have hnull_pt : ∀ c : ℝ,
      (MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace d × ℝ))
        (Set.univ ×ˢ ({c} : Set ℝ)) = 0 := by
    intro c
    change (MeasureTheory.volume.prod MeasureTheory.volume) (Set.univ ×ˢ ({c} : Set ℝ)) = 0
    rw [MeasureTheory.Measure.prod_prod, MeasureTheory.measure_singleton, mul_zero]
  refine MeasureTheory.measure_mono_null ?_
    (MeasureTheory.measure_union_null (hnull_pt a) (hnull_pt 0))
  rintro ⟨x, r⟩ hnot
  change ¬ ((x, r) ∈ Set.univ ×ˢ Set.Icc a 0 ↔ (x, r) ∈ Set.univ ×ˢ Set.Ioo a 0) at hnot
  simp only [Set.mem_prod, Set.mem_univ, true_and, Set.mem_Icc, Set.mem_Ioo] at hnot
  by_cases hIcc : a ≤ r ∧ r ≤ 0
  · have hnotIoo : ¬ (a < r ∧ r < 0) := fun hIoo => hnot (iff_of_true hIcc hIoo)
    rcases eq_or_lt_of_le hIcc.1 with rfl | hlt1
    · exact Or.inl ⟨ trivial, rfl ⟩
    · rcases eq_or_lt_of_le hIcc.2 with rfl | hlt2
      · exact Or.inr ⟨ trivial, rfl ⟩
      · exact (hnotIoo ⟨hlt1, hlt2⟩).elim
  · exact (hnot (iff_of_false hIcc fun hIoo => hIcc ⟨hIoo.1.le, hIoo.2.le⟩)).elim

/-- Tonelli iterated-integral representation
`J_k(F) = ∫_{ℝ^d} (∫_{-2^{-k}}^0 |F(x, r)|² dr) dx` (`pde:conv:W5-thm22-setup`). -/
theorem stripNormSqENN_eq_iterated_lintegral {d : ℕ} (k : ℕ) {F : TangentialSpace d × ℝ → ℂ}
    (hF : AEMeasurable F MeasureTheory.volume) :
    stripNormSqENN k F =
      ∫⁻ x : TangentialSpace d,
        ∫⁻ r in Set.Icc (-((2 : ℝ) ^ k)⁻¹) (0 : ℝ),
          ENNReal.ofReal (‖F (x, r)‖ ^ 2) := by
  unfold stripNormSqENN
  rw [halfSpaceStrip_eq_univ_prod, ← MeasureTheory.lintegral_indicator
    (MeasurableSet.univ.prod measurableSet_Icc)]
  have hmeas : AEMeasurable
      ((Set.univ ×ˢ Set.Icc (-((2 : ℝ) ^ k)⁻¹) (0 : ℝ)).indicator
        fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖F y‖ ^ 2))
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
    have hvol : (MeasureTheory.volume : MeasureTheory.Measure (TangentialSpace d × ℝ)) =
        MeasureTheory.volume.prod MeasureTheory.volume := rfl
    rw [← hvol]
    exact ((ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const 2).comp measurable_norm)).comp_aemeasurable hF).indicator
        (MeasurableSet.univ.prod measurableSet_Icc)
  change ∫⁻ y, (Set.univ ×ˢ Set.Icc (-((2 : ℝ) ^ k)⁻¹) (0 : ℝ)).indicator
      (fun y => ENNReal.ofReal (‖F y‖ ^ 2)) y
      ∂(MeasureTheory.volume.prod MeasureTheory.volume) = _
  rw [MeasureTheory.lintegral_prod _ hmeas]
  refine MeasureTheory.lintegral_congr fun x => ?_
  rw [← MeasureTheory.lintegral_indicator measurableSet_Icc]
  refine MeasureTheory.lintegral_congr fun r => ?_
  by_cases hr : r ∈ Set.Icc (-((2 : ℝ) ^ k)⁻¹) (0 : ℝ) <;> simp [hr]

/-- Chart image of the boundary strip: `Φ(W ∩ S_δ) = Φ(W) ∩ {-δ < y_2 < 0}`
(`pde:prop:W5-boundary` Step 5). -/
theorem BoundaryChart.image_inter_strip {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) (δ : ℝ) :
    chart.Φ '' (chart.W ∩ S.strip δ) =
      chart.Φ '' chart.W ∩ {y : ChartSpace n | -δ < y.2 ∧ y.2 < 0} := by
  ext y
  constructor
  · rintro ⟨z, ⟨hzW, hzS⟩, rfl⟩
    rw [Setting.mem_strip_iff] at hzS
    refine ⟨⟨z, hzW, rfl⟩, ?_⟩
    change -δ < (chart.Φ z).2 ∧ (chart.Φ z).2 < 0
    rwa [chart.last_eq_r z hzW]
  · rintro ⟨⟨z, hzW, rfl⟩, hy⟩
    refine ⟨z, ⟨hzW, (Setting.mem_strip_iff S δ z).mpr ?_⟩, rfl⟩
    change -δ < (chart.Φ z).2 ∧ (chart.Φ z).2 < 0 at hy
    rwa [chart.last_eq_r z hzW] at hy

end StripNorms

/-! ## 3. Primary convention structure `Catlin.C87.thm22Setup` (`pde:conv:W5-thm22-setup`) -/

section SetupStructure

variable {n : ℕ}

/-- [pde:conv:W5-thm22-setup] Standing geometric, neighbourhood, cutoff, and dyadic choices for
the proof of Theorem 2.2 (Catlin 1987, §2, pp. 136–139):
1. Admissible boundary chart `chartStar` (`𝒱_* = (W, V_*, Φ, L)`) at `z₀ ∈ bΩ` with `W ⊆ V` and
   universal `C^2` extension across `bΩ` for all weights `λ ∈ C^2_os(V ∩ Ω̄)`.
2. Open sets `V₀, V₁` with `z₀ ∈ V₀`, `closure V₀ ⊆ V₁`, `closure V₁ ⊆ V_*` (inducing admissible
   charts `chart₁ = (W, V₁, Φ, L)` and `chartPrime = (W, V₀, Φ, L)`, `K₀ = Φ(closure V₀)`, and
   `κ_min, κ_max` on `Φ(closure V_*)`).
3. Open `O₁` with `K₀ ⊆ O₁` and `closure O₁` compact `⊆ Φ(V₁)`, and smooth compactly supported
   cutoffs `η ∈ C_c^∞(Φ(V₁))` (`0 ≤ η ≤ 1`, `η = 1` on `closure O₁`), `χ₀ ∈ C_c^∞(O₁)` (`χ₀ = 1`
   on `K₀`), and `χTilde ∈ C_c^∞(Φ(W))` (`χTilde = 1` on `Φ(closure V_*)`).
4. Dyadic cutoff package `dyadicCutoff` (defaulting to `Catlin.C87.dyadic`) and minimal `k₀ ∈ ℕ`
   (`thm22MinK0 δ₁`) with `2^{-k₀} < δ₁`. -/
structure thm22Setup (S : Setting n) (z₀ : Cn n) (V : Set (Cn n)) (p q : ℕ) (δ₁ : ℝ) where
  hz₀ : z₀ ∈ frontier S.Ω
  isOpen_V : IsOpen V
  z₀_mem_V : z₀ ∈ V
  V_sub_Nhd : V ⊆ S.Nhd
  psc_V : LeviPseudoconvexOn S V
  hp_le : p ≤ n
  hq_pos : 1 ≤ q
  hq_le : q ≤ n
  hδ₁ : 0 < δ₁
  chartStar : BoundaryChart S z₀
  W_sub_V : chartStar.W ⊆ V
  c2_of_oneSided : ∀ ⦃lam : Cn n → ℝ⦄, lam ∈ oneSidedC2 S.Ω V →
    CkUpToBoundary 2 S.Ω chartStar.W lam
  V₀ : Set (Cn n)
  V₁ : Set (Cn n)
  isOpen_V₀ : IsOpen V₀
  isOpen_V₁ : IsOpen V₁
  z₀_mem_V₀ : z₀ ∈ V₀
  clV₀_sub_V₁ : closure V₀ ⊆ V₁
  clV₁_sub_VStar : closure V₁ ⊆ chartStar.V
  O₁ : Set (ChartSpace n)
  isOpen_O₁ : IsOpen O₁
  K₀_sub_O₁ : chartStar.Φ '' closure V₀ ⊆ O₁
  compact_clO₁ : IsCompact (closure O₁)
  clO₁_sub_image_V₁ : closure O₁ ⊆ chartStar.Φ '' V₁
  η : ChartSpace n → ℝ
  smooth_η : ContDiff ℝ ∞ η
  compactSupport_η : HasCompactSupport η
  tsupport_η_sub : tsupport η ⊆ chartStar.Φ '' V₁
  η_nonneg : ∀ y : ChartSpace n, 0 ≤ η y
  η_le_one : ∀ y : ChartSpace n, η y ≤ 1
  η_eq_one_on_clO₁ : ∀ y ∈ closure O₁, η y = 1
  χ₀ : ChartSpace n → ℝ
  smooth_χ₀ : ContDiff ℝ ∞ χ₀
  compactSupport_χ₀ : HasCompactSupport χ₀
  tsupport_χ₀_sub : tsupport χ₀ ⊆ O₁
  χ₀_eq_one_on_K₀ : ∀ y ∈ chartStar.Φ '' closure V₀, χ₀ y = 1
  χTilde : ChartSpace n → ℝ
  smooth_χTilde : ContDiff ℝ ∞ χTilde
  compactSupport_χTilde : HasCompactSupport χTilde
  tsupport_χTilde_sub : tsupport χTilde ⊆ chartStar.Φ '' chartStar.W
  χTilde_eq_one_on_clVStar : ∀ y ∈ chartStar.Φ '' closure chartStar.V, χTilde y = 1
  dyadicCutoff : DyadicCutoff := dyadic

/-- Hypothesis bundle for the weight family `(λ_δ)_{δ ∈ (0, δ₁)}` of Theorem 2.2 (`c87:thm:2.2`):
`0 < c`, `0 < ε`, `0 < δ₁`, and for every `δ ∈ (0, δ₁)`, `lam δ ∈ C^2_os(V ∩ Ω̄)` satisfies
(i) `|lam δ| ≤ 1` on `V ∩ closure S.Ω`,
(ii) `S.oneSidedHq (lam δ) z f ≥ c * δ^(-2ε) * |f|_g²` on `V ∩ S.strip δ`,
(iii) `S.oneSidedHq (lam δ) z f ≥ 0` on `V ∩ closure S.Ω`. -/
structure IsThm22WeightFamily (S : Setting n) (V : Set (Cn n)) (p q : ℕ)
    (c ε δ₁ : ℝ) (lam : ℝ → Cn n → ℝ) : Prop where
  hc : 0 < c
  hε : 0 < ε
  hδ₁ : 0 < δ₁
  mem_oneSided : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, lam δ ∈ oneSidedC2 S.Ω V
  abs_le_one : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, ∀ z ∈ V ∩ closure S.Ω, |lam δ z| ≤ 1
  strip_lower : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, ∀ z ∈ V ∩ S.strip δ, ∀ f : FormFiber n p q,
    c * δ ^ (-(2 * ε)) * S.fiberNormSq z f ≤ S.oneSidedHq (lam δ) z f
  closure_nonneg : ∀ δ ∈ Set.Ioo (0 : ℝ) δ₁, ∀ z ∈ V ∩ closure S.Ω, ∀ f : FormFiber n p q,
    0 ≤ S.oneSidedHq (lam δ) z f

namespace thm22Setup

variable {S : Setting n} {z₀ : Cn n} {V : Set (Cn n)} {p q : ℕ} {δ₁ : ℝ}
variable (setup : thm22Setup S z₀ V p q δ₁)

/-- Ambient chart domain `W` of `𝒱_* = (W, V_*, Φ, L)`. -/
abbrev W : Set (Cn n) := setup.chartStar.W

/-- Inner domain `V_*` of `𝒱_* = (W, V_*, Φ, L)`. -/
abbrev VStar : Set (Cn n) := setup.chartStar.V

/-- Chart diffeomorphism `Φ : Cn n → ChartSpace n` of `𝒱_*`. -/
noncomputable abbrev Φ : Cn n → ChartSpace n := setup.chartStar.Φ

/-- Inverse chart map `Φ⁻¹ : ChartSpace n → Cn n` of `𝒱_*`. -/
noncomputable abbrev Φinv : ChartSpace n → Cn n := setup.chartStar.Φinv

/-- Strongly adapted orthonormal `(1,0)` frame `L : Fin n → VField n` of `𝒱_*`. -/
noncomputable abbrev L : Fin n → VField n := setup.chartStar.L

/-- Tangential dimension `d = 2n - 1`. -/
@[nolint unusedArguments]
def d (_ : thm22Setup S z₀ V p q δ₁) : ℕ := 2 * n - 1

/-- Minimal dyadic index `k₀ ∈ ℕ` with `2^{-k₀} < δ₁` (`pde:conv:W5-thm22-setup` (4)). -/
@[nolint unusedArguments]
noncomputable def k₀ (_ : thm22Setup S z₀ V p q δ₁) : ℕ := thm22MinK0 δ₁

/-- Compact image `K₀ := Φ(closure V₀)` (`pde:conv:W5-thm22-setup` (2)). -/
def K₀ : Set (ChartSpace n) := setup.Φ '' closure setup.V₀

/-- Minimum chart density `κ_min` over `Φ(closure V_*)` (`pde:conv:W5-thm22-setup` (2)). -/
noncomputable def κMin : ℝ := kappaMin S setup.chartStar

/-- Maximum chart density `κ_max` over `Φ(closure V_*)` (`pde:conv:W5-thm22-setup` (2)). -/
noncomputable def κMax : ℝ := kappaMax S setup.chartStar

/-- `bΩ` is Levi pseudoconvex in `W` (`pde:conv:W5-thm22-setup` (1)). -/
theorem psc_W : LeviPseudoconvexOn S setup.W :=
  fun z hzW hrz ξ hξ => setup.psc_V z (setup.W_sub_V hzW) hrz ξ hξ

theorem z₀_mem_V₁ : z₀ ∈ setup.V₁ :=
  setup.clV₀_sub_V₁ (subset_closure setup.z₀_mem_V₀)

theorem V₀_sub_V₁ : setup.V₀ ⊆ setup.V₁ :=
  subset_closure.trans setup.clV₀_sub_V₁

theorem V₁_sub_VStar : setup.V₁ ⊆ setup.VStar :=
  subset_closure.trans setup.clV₁_sub_VStar

theorem clV₀_sub_VStar : closure setup.V₀ ⊆ setup.VStar :=
  setup.clV₀_sub_V₁.trans setup.V₁_sub_VStar

theorem V₁_sub_W : setup.V₁ ⊆ setup.W :=
  setup.V₁_sub_VStar.trans setup.chartStar.V_sub_W

theorem V₀_sub_W : setup.V₀ ⊆ setup.W :=
  setup.V₀_sub_V₁.trans setup.V₁_sub_W

theorem clV₀_sub_V : closure setup.V₀ ⊆ V :=
  (setup.clV₀_sub_VStar.trans setup.chartStar.V_sub_W).trans setup.W_sub_V

theorem compact_clV₁ : IsCompact (closure setup.V₁) :=
  setup.chartStar.compact_clV.of_isClosed_subset isClosed_closure
    (setup.clV₁_sub_VStar.trans subset_closure)

theorem compact_clV₀ : IsCompact (closure setup.V₀) :=
  setup.compact_clV₁.of_isClosed_subset isClosed_closure
    (setup.clV₀_sub_V₁.trans subset_closure)

/-- Admissible boundary chart `𝒱₁ := (W, V₁, Φ, L)` (`pde:conv:W5-thm22-setup` (2)). -/
noncomputable def chart₁ : BoundaryChart S z₀ :=
  setup.chartStar.shrink_V setup.isOpen_V₁ setup.z₀_mem_V₁ setup.clV₁_sub_VStar

/-- Admissible boundary chart `𝒱' := (W, V₀, Φ, L)` (`pde:conv:W5-thm22-setup` (2)). -/
noncomputable def chartPrime : BoundaryChart S z₀ :=
  setup.chartStar.shrink_V setup.isOpen_V₀ setup.z₀_mem_V₀ setup.clV₀_sub_VStar

@[simp] theorem chart₁_W : setup.chart₁.W = setup.W := rfl
@[simp] theorem chart₁_V : setup.chart₁.V = setup.V₁ := rfl
@[simp] theorem chart₁_Φ : setup.chart₁.Φ = setup.Φ := rfl
@[simp] theorem chart₁_Φinv : setup.chart₁.Φinv = setup.Φinv := rfl
@[simp] theorem chart₁_L : setup.chart₁.L = setup.L := rfl

@[simp] theorem chartPrime_W : setup.chartPrime.W = setup.W := rfl
@[simp] theorem chartPrime_V : setup.chartPrime.V = setup.V₀ := rfl
@[simp] theorem chartPrime_Φ : setup.chartPrime.Φ = setup.Φ := rfl
@[simp] theorem chartPrime_Φinv : setup.chartPrime.Φinv = setup.Φinv := rfl
@[simp] theorem chartPrime_L : setup.chartPrime.L = setup.L := rfl

theorem chartPrime_W_sub_V : setup.chartPrime.W ⊆ V := setup.W_sub_V

theorem standingStar : standingChart S setup.chartStar p q :=
  standingChart.of_bounds setup.chartStar setup.hp_le setup.hq_pos setup.hq_le

theorem standing₁ : standingChart S setup.chart₁ p q :=
  standingChart.of_bounds setup.chart₁ setup.hp_le setup.hq_pos setup.hq_le

theorem standingPrime : standingChart S setup.chartPrime p q :=
  standingChart.of_bounds setup.chartPrime setup.hp_le setup.hq_pos setup.hq_le

theorem isCompact_K₀ : IsCompact setup.K₀ :=
  setup.chartPrime.isCompact_image_clV

theorem K₀_sub_image_V₁ : setup.K₀ ⊆ setup.Φ '' setup.V₁ :=
  Set.image_mono setup.clV₀_sub_V₁

theorem κMin_pos : 0 < setup.κMin :=
  kappaMin_pos S setup.chartStar

theorem isLeast_k₀ : IsLeast {k : ℕ | ((2 : ℝ) ^ k)⁻¹ < δ₁} setup.k₀ :=
  isLeast_thm22MinK0 setup.hδ₁

theorem two_pow_inv_k₀_lt : ((2 : ℝ) ^ setup.k₀)⁻¹ < δ₁ :=
  two_pow_inv_thm22MinK0_lt setup.hδ₁

theorem dyadic_scale_mem_Ioo {k : ℕ} (hk : setup.k₀ ≤ k) :
    ((2 : ℝ) ^ k)⁻¹ ∈ Set.Ioo (0 : ℝ) δ₁ :=
  mem_Ioo_of_thm22MinK0_le setup.hδ₁ hk

theorem c2_weight_of_family {c ε : ℝ} {lam : ℝ → Cn n → ℝ}
    (hfam : IsThm22WeightFamily S V p q c ε δ₁ lam) {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) δ₁) :
    CkUpToBoundary 2 S.Ω setup.W (lam δ) :=
  setup.c2_of_oneSided (hfam.mem_oneSided δ hδ)

theorem tsupport_χ₀_sub_image_clVStar :
    tsupport setup.χ₀ ⊆ setup.Φ '' closure setup.VStar :=
  setup.tsupport_χ₀_sub.trans
    (subset_closure.trans (setup.clO₁_sub_image_V₁.trans
      (Set.image_mono (setup.V₁_sub_VStar.trans subset_closure))))

/-- Any function vanishing outside `O₁` satisfies `η * f = f` everywhere (`pde:prop:W5-boundary` Step 10). -/
theorem η_mul_eq_of_support_sub_O₁ {f : ChartSpace n → ℂ}
    (hf : Function.support f ⊆ setup.O₁) (y : ChartSpace n) :
    (setup.η y : ℂ) * f y = f y := by
  by_cases hy : y ∈ setup.O₁
  · rw [setup.η_eq_one_on_clO₁ y (subset_closure hy), Complex.ofReal_one, one_mul]
  · have hf0 : f y = 0 := Classical.not_not.mp fun hne => hy (hf hne)
    rw [hf0, mul_zero]

/-! ### Truncated chart vector fields `X̃`, zero-extended `Xa`, and truncated matrices `T̃₀, S̃₀` -/

/-- Untruncated chart vector-field action `(Xa)(y)` extended by `0` outside `Φ(W)`
(`pde:lem:W5-frame-commutator-sum`). -/
noncomputable def chartFieldApply (X : CVField n) (a : ChartSpace n → ℂ)
    (y : ChartSpace n) : ℂ :=
  open Classical in
  if y ∈ setup.Φ '' setup.W then
    ∑ μ : Fin (2 * n), cvfieldChartCoeff setup.chartStar X μ y * partialChart μ a y
  else 0

/-- Truncated chart vector-field coefficient `X̃^μ(y) = χ̃(y) X^μ(y) ∈ C_c^∞(ℝ^{d+1})`
(`pde:conv:W5-thm22-setup`). -/
noncomputable def tildeXCoeff (X : CVField n) (μ : Fin (2 * n)) (y : ChartSpace n) : ℂ :=
  (setup.χTilde y : ℂ) * cvfieldChartCoeff setup.chartStar X μ y

/-- Truncated chart differential operator `(X̃ a)(y) = ∑_μ (χ̃ X^μ)(y) ∂_{y_μ} a(y)`
(`pde:conv:W5-thm22-setup`). -/
noncomputable def tildeXApply (X : CVField n) (a : ChartSpace n → ℂ)
    (y : ChartSpace n) : ℂ :=
  ∑ μ : Fin (2 * n), setup.tildeXCoeff X μ y * partialChart μ a y

/-- Truncation `T̃(y) = χ̃(y) • T(y)` of a chart-domain operator/matrix `T` (`pde:conv:W5-thm22-setup`). -/
noncomputable def cutoffChart {E : Type*} [SMul ℝ E] (T : ChartSpace n → E)
    (y : ChartSpace n) : E :=
  setup.χTilde y • T y

/-- Truncation `T̃(y) = χ̃(y) • T(Φ⁻¹(y))` of an ambient `W`-domain operator/matrix `T`
(`T̃₀ := χ̃ T₀`, `S̃₀ := χ̃ S₀` in `pde:conv:W5-thm22-setup`). -/
noncomputable def cutoffAmbient {E : Type*} [SMul ℝ E] (T : Cn n → E)
    (y : ChartSpace n) : E :=
  setup.χTilde y • chartIdentify setup.chartStar T y

theorem hasCompactSupport_cutoffChart {E : Type*} [Zero E] [SMulWithZero ℝ E]
    (T : ChartSpace n → E) :
    HasCompactSupport (setup.cutoffChart T) := by
  refine setup.compactSupport_χTilde.of_isClosed_subset isClosed_closure
    (closure_minimal (fun y hy => ?_) isClosed_closure)
  exact subset_closure fun h0 => hy (by simp [cutoffChart, h0])

theorem contDiff_cutoffChart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ChartSpace n → E} (hT : ContDiffOn ℝ ∞ T (setup.Φ '' setup.W)) :
    ContDiff ℝ ∞ (setup.cutoffChart T) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ setup.Φ '' setup.W
  · exact ((setup.smooth_χTilde.contDiffOn.smul hT).contDiffAt
      (setup.chartStar.isOpen_image.mem_nhds hy))
  · have hy_not : y ∈ (tsupport setup.χTilde)ᶜ :=
      fun hm => hy (setup.tsupport_χTilde_sub hm)
    have hopen : IsOpen ((tsupport setup.χTilde)ᶜ) := isClosed_closure.isOpen_compl
    have hev : (0 : ChartSpace n → E) =ᶠ[nhds y] setup.cutoffChart T := by
      filter_upwards [hopen.mem_nhds hy_not] with w hw
      have h0 : setup.χTilde w = 0 := image_eq_zero_of_notMem_tsupport hw
      simp [cutoffChart, h0]
    exact contDiffAt_const.congr_of_eventuallyEq hev.symm

theorem contDiff_cutoffAmbient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Cn n → E} (hT : ContDiffOn ℝ ∞ T setup.W) :
    ContDiff ℝ ∞ (setup.cutoffAmbient T) :=
  setup.contDiff_cutoffChart (hT.comp setup.chartStar.smooth_Φinv setup.chartStar.mapsTo_Φinv)

theorem hasCompactSupport_tildeXCoeff (X : CVField n) (μ : Fin (2 * n)) :
    HasCompactSupport (setup.tildeXCoeff X μ) := by
  have heq : setup.tildeXCoeff X μ = setup.cutoffChart (cvfieldChartCoeff setup.chartStar X μ) := by
    funext y; simp [tildeXCoeff, cutoffChart, Complex.real_smul]
  rw [heq]
  exact setup.hasCompactSupport_cutoffChart _

theorem contDiff_tildeXCoeff {X : CVField n} (hX : X.SmoothOn setup.W) (μ : Fin (2 * n)) :
    ContDiff ℝ ∞ (setup.tildeXCoeff X μ) := by
  have heq : setup.tildeXCoeff X μ = setup.cutoffChart (cvfieldChartCoeff setup.chartStar X μ) := by
    funext y; simp [tildeXCoeff, cutoffChart, Complex.real_smul]
  rw [heq]
  exact setup.contDiff_cutoffChart (contDiffOn_cvfieldChartCoeff setup.chartStar hX μ)

/-- When `tsupport a ⊆ Φ(closure V_*)`, `chartFieldApply X a` and `tildeXApply X a` agree
identically on all of `ChartSpace n` (`pde:lem:W5-frame-commutator-sum` Step 1). -/
theorem chartFieldApply_eq_tildeXApply_of_tsupport (X : CVField n) {a : ChartSpace n → ℂ}
    (ha : tsupport a ⊆ setup.Φ '' closure setup.VStar) :
    setup.chartFieldApply X a = setup.tildeXApply X a := by
  classical
  funext y
  by_cases hy : y ∈ setup.Φ '' closure setup.VStar
  · have hyW : y ∈ setup.Φ '' setup.W :=
      Set.image_mono setup.chartStar.clV_sub_W hy
    have hχ1 : setup.χTilde y = 1 := setup.χTilde_eq_one_on_clVStar y hy
    simp [chartFieldApply, hyW, tildeXApply, tildeXCoeff, hχ1]
  · have hy_not : y ∈ (tsupport a)ᶜ := fun hm => hy (ha hm)
    have hopen : IsOpen ((tsupport a)ᶜ) := isClosed_closure.isOpen_compl
    have hev : a =ᶠ[nhds y] 0 := by
      filter_upwards [hopen.mem_nhds hy_not] with w hw
      exact image_eq_zero_of_notMem_tsupport hw
    have hp0 : ∀ μ : Fin (2 * n), partialChart μ a y = 0 := by
      intro μ
      simp [partialChart, hev.fderiv_eq]
    by_cases hyW : y ∈ setup.Φ '' setup.W <;>
      simp [chartFieldApply, tildeXApply, hyW, hp0]

/-! ### Localized dyadic form pieces `v_k`, thin-strip `J_k`, and `B(u) := B_{𝒱_*}(u)` -/

/-- Localized dyadic chart coefficient `(v^a_k)_{I,J} = η P_k a_{I,J}` (`pde:conv:W5-thm22-setup`,
`pde:lem:W5-localize`). -/
noncomputable def localizedChartCoeff (k : ℕ) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) (y : ChartSpace n) : ℂ :=
  (setup.η y : ℂ) *
    setup.dyadicCutoff.P_tan k (chartCoeff setup.chartStar u I J) y

/-- Localized dyadic `(p,q)`-form `v_k` (`pde:conv:W5-thm22-setup`): its frame coefficients on
`W` (hence on `W ∩ closure S.Ω`) are `(η P_k a_{I,J}) ∘ Φ`, and `v_k` vanishes outside `W`. -/
noncomputable def v (k : ℕ) (u : PQForm n p q) : PQForm n p q :=
  open Classical in
  fun z =>
    if z ∈ setup.W then
      ofFrameCoeff (fun j => setup.L j z)
        (FormFiber.ofCoeff fun I J => setup.localizedChartCoeff k u I J (setup.Φ z))
    else 0

/-- Scalar thin-strip integral `J_k(F) ∈ [0, ∞]` (`pde:conv:W5-thm22-setup`). -/
@[nolint unusedArguments]
noncomputable abbrev J_ENN (_ : thm22Setup S z₀ V p q δ₁) (k : ℕ) (F : ChartSpace n → ℂ) :
    ENNReal :=
  stripNormSqENN k F

/-- Real-valued scalar thin-strip integral `(J_k(F)).toReal`. -/
@[nolint unusedArguments]
noncomputable abbrev J (_ : thm22Setup S z₀ V p q δ₁) (k : ℕ) (F : ChartSpace n → ℂ) : ℝ :=
  stripNormSqReal k F

/-- `(I, J)`-summed thin-strip integral `∑'_{I,J} J_k(A_{I,J}) ∈ [0, ∞]`. -/
@[nolint unusedArguments]
noncomputable abbrev JArray_ENN (_ : thm22Setup S z₀ V p q δ₁) (k : ℕ)
    (A : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ) : ENNReal :=
  stripNormSqArrayENN k A

/-- Real-valued `(I, J)`-summed thin-strip integral. -/
@[nolint unusedArguments]
noncomputable abbrev JArray (_ : thm22Setup S z₀ V p q δ₁) (k : ℕ)
    (A : MultiIdx n p → MultiIdx n q → ChartSpace n → ℂ) : ℝ :=
  stripNormSqArrayReal k A

/-- Standing notation `B(u) := B_{𝒱_*}(u)` (`pde:conv:W5-thm22-setup`). -/
noncomputable abbrev B (u : PQForm n p q) : ℝ :=
  BChart S setup.chartStar u

theorem v_eq_zero_outside_W (k : ℕ) (u : PQForm n p q) {z : Cn n} (hz : z ∉ setup.W) :
    setup.v k u z = 0 := by
  simp [v, hz]

@[simp] theorem localizedChartCoeff_zero (k : ℕ) (I : MultiIdx n p) (J : MultiIdx n q) :
    setup.localizedChartCoeff k (0 : PQForm n p q) I J = 0 := by
  funext y
  have hP0 : setup.dyadicCutoff.P_tan k (0 : ChartSpace n → ℂ) y = 0 := by
    simp [DyadicCutoff.P_tan, dyadicTangentialMultiplier, tangentialMultiplierFn,
      fourierIntegralRd, fourierInvIntegralRd]
  simp [localizedChartCoeff, hP0]

@[simp] theorem v_zero (k : ℕ) :
    setup.v k (0 : PQForm n p q) = 0 := by
  classical
  funext z
  by_cases hz : z ∈ setup.W
  · have hc0 : (FormFiber.ofCoeff fun I J =>
        setup.localizedChartCoeff k (0 : PQForm n p q) I J (setup.Φ z)) = 0 := by
      apply FormFiber.ext
      intro I J
      simp
    simp only [v, hz, ↓reduceIte]
    rw [hc0, ofFrameCoeff_zero]
    rfl
  · simp [v, hz]

/-- On `W` (and in particular on `W ∩ closure S.Ω`), the `(I, J)` frame coefficient of `v_k`
equals `(η P_k a_{I,J}) ∘ Φ` (`pde:conv:W5-thm22-setup`). -/
theorem formFrameCoeffIJ_v_on_W (k : ℕ) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) {z : Cn n} (hz : z ∈ setup.W) :
    formFrameCoeffIJ setup.L (setup.v k u) I J z =
      setup.localizedChartCoeff k u I J (setup.Φ z) := by
  have hdet := (setup.chartStar.adapted.orthonormal z hz).det_frameMatrix_ne_zero
  change FormFiber.coeff (frameCoeff (fun j => setup.L j z) (setup.v k u z)) I J = _
  simp only [v, hz, ↓reduceIte]
  rw [frameCoeff_ofFrameCoeff hdet, FormFiber.coeff_ofCoeff]

/-- On the entire closed half-space `H_- = halfSpaceClosed (2n - 1)`, the chart coefficient of
`v_k` in `chart₁` (or `chartStar` / `chartPrime`) equals `η P_k a_{I,J}` (`pde:lem:W5-localize`). -/
theorem chartCoeff_v_eq_on_halfSpaceClosed (k : ℕ) (u : PQForm n p q)
    (I : MultiIdx n p) (J : MultiIdx n q) {y : ChartSpace n}
    (hy : y ∈ halfSpaceClosed (2 * n - 1)) :
    chartCoeff setup.chart₁ (setup.v k u) I J y =
      setup.localizedChartCoeff k u I J y := by
  change chartCoeff setup.chartStar (setup.v k u) I J y = _
  have hy2 : y.2 ≤ 0 := hy
  by_cases hyW : y ∈ setup.Φ '' setup.W
  · have hzW : setup.Φinv y ∈ setup.W := setup.chartStar.mapsTo_Φinv hyW
    have hri : setup.Φ (setup.Φinv y) = y := setup.chartStar.right_inv hyW
    simp only [chartCoeff, hyW, hy2, and_self, ↓reduceIte]
    rw [setup.formFrameCoeffIJ_v_on_W k u I J hzW, hri]
  · simp only [chartCoeff, hyW, false_and, ↓reduceIte]
    have hy_not_V1 : y ∉ setup.Φ '' setup.V₁ :=
      fun hm => hyW (Set.image_mono setup.V₁_sub_W hm)
    have hy_not_tsupp : y ∉ tsupport setup.η :=
      fun hm => hy_not_V1 (setup.tsupport_η_sub hm)
    have hη0 : setup.η y = 0 := image_eq_zero_of_notMem_tsupport hy_not_tsupp
    simp [localizedChartCoeff, hη0]

/-- Support of `v_k` in `closure S.Ω` is always contained in `V₁` (`pde:lem:W5-localize` Step 1). -/
theorem supportedInClosure_v_V₁ (k : ℕ) (u : PQForm n p q) :
    SupportedInClosure S.Ω setup.V₁ (setup.v k u) := by
  let K : Set (Cn n) := setup.Φinv '' tsupport setup.η
  have htsupp_sub_W : tsupport setup.η ⊆ setup.Φ '' setup.W :=
    setup.tsupport_η_sub.trans (Set.image_mono setup.V₁_sub_W)
  have hK_comp : IsCompact K :=
    setup.compactSupport_η.image_of_continuousOn
      (setup.chartStar.smooth_Φinv.continuousOn.mono htsupp_sub_W)
  have hK_sub_V₁ : K ⊆ setup.V₁ := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z, hzV₁, rfl⟩ := setup.tsupport_η_sub hy
    have hli : setup.Φinv (setup.chartStar.Φ z) = z :=
      setup.chartStar.left_inv z (setup.V₁_sub_W hzV₁)
    rwa [hli]
  refine (closure_minimal ?_ hK_comp.isClosed).trans hK_sub_V₁
  rintro z ⟨_, hne⟩
  by_cases hzW : z ∈ setup.W
  · by_contra hnotK
    have hz_not_tsupp : setup.Φ z ∉ tsupport setup.η := by
      intro hm
      apply hnotK
      refine ⟨setup.Φ z, hm, ?_⟩
      exact setup.chartStar.left_inv z hzW
    have hη0 : setup.η (setup.Φ z) = 0 := image_eq_zero_of_notMem_tsupport hz_not_tsupp
    have hc0 : (FormFiber.ofCoeff fun I J =>
        setup.localizedChartCoeff k u I J (setup.Φ z)) = 0 := by
      apply FormFiber.ext
      intro I J
      simp [localizedChartCoeff, hη0]
    refine hne ?_
    simp only [v, hzW, ↓reduceIte]
    rw [hc0, ofFrameCoeff_zero]
  · exact (hne (setup.v_eq_zero_outside_W k u hzW)).elim

/-! ### Constructive zero-axiom builder `thm22Setup.ofBoundaryChart` -/

/-- Constructive zero-axiom builder for `thm22Setup`: given any admissible boundary chart
`chart₀ : BoundaryChart S z₀` with `chart₀.W ⊆ V` (together with the standing hypotheses on
`(S, z₀, V, p, q, δ₁)`), produces a complete `thm22Setup S z₀ V p q δ₁` via
`BoundaryChart.shrinkForOneSidedC2`, metric ball shrinking, finite-dimensional smooth Urysohn,
and `thm22MinK0`. -/
noncomputable def ofBoundaryChart (S : Setting n) {z₀ : Cn n} (V : Set (Cn n))
    (p q : ℕ) (δ₁ : ℝ)
    (hV_open : IsOpen V) (hV_Nhd : V ⊆ S.Nhd) (hpsc_V : LeviPseudoconvexOn S V)
    (hp_le : p ≤ n) (hq_pos : 1 ≤ q) (hq_le : q ≤ n) (hδ₁ : 0 < δ₁)
    (chart₀ : BoundaryChart S z₀) (hW₀_sub_V : chart₀.W ⊆ V) :
    thm22Setup S z₀ V p q δ₁ := by
  let chartStar : BoundaryChart S z₀ := chart₀.shrinkForOneSidedC2
  have hW_sub_V : chartStar.W ⊆ V := chart₀.shrinkForOneSidedC2_W_sub_W.trans hW₀_sub_V
  have hc2 : ∀ ⦃lam : Cn n → ℝ⦄, lam ∈ oneSidedC2 S.Ω V →
      CkUpToBoundary 2 S.Ω chartStar.W lam :=
    fun _ hlam => chart₀.ckUpToBoundary_shrinkForOneSidedC2
      (oneSidedC2.mono chart₀.isOpen_W hW₀_sub_V hlam)
  have hex_r : ∃ r : ℝ, 0 < r ∧ Metric.closedBall z₀ r ⊆ chartStar.V :=
    Metric.nhds_basis_closedBall.mem_iff.mp (chartStar.isOpen_V.mem_nhds chartStar.z₀_mem_V)
  let r : ℝ := Classical.choose hex_r
  have hr_pos : 0 < r := (Classical.choose_spec hex_r).1
  have hr_sub : Metric.closedBall z₀ r ⊆ chartStar.V := (Classical.choose_spec hex_r).2
  let V₁ : Set (Cn n) := Metric.ball z₀ r
  let V₀ : Set (Cn n) := Metric.ball z₀ (r / 2)
  have hclV₁ : closure V₁ ⊆ chartStar.V :=
    Metric.closure_ball_subset_closedBall.trans hr_sub
  have hclV₀ : closure V₀ ⊆ V₁ :=
    Metric.closure_ball_subset_closedBall.trans
      (Metric.closedBall_subset_ball (half_lt_self hr_pos))
  let chartPrime : BoundaryChart S z₀ :=
    chartStar.shrink_V Metric.isOpen_ball (Metric.mem_ball_self (half_pos hr_pos))
      (hclV₀.trans (subset_closure.trans hclV₁))
  let K₀ : Set (ChartSpace n) := chartStar.Φ '' closure V₀
  have hK₀_comp : IsCompact K₀ := chartPrime.isCompact_image_clV
  have himg_V₁_open : IsOpen (chartStar.Φ '' V₁) :=
    chartStar.isOpen_image_of_subset Metric.isOpen_ball (subset_closure.trans (hclV₁.trans chartStar.V_sub_W))
  have hK₀_sub : K₀ ⊆ chartStar.Φ '' V₁ := Set.image_mono hclV₀
  have hex_L : ∃ L : Set (ChartSpace n), IsCompact L ∧ K₀ ⊆ interior L ∧ L ⊆ chartStar.Φ '' V₁ :=
    exists_compact_between hK₀_comp himg_V₁_open hK₀_sub
  let Lset : Set (ChartSpace n) := Classical.choose hex_L
  have hL_comp : IsCompact Lset := (Classical.choose_spec hex_L).1
  have hK₀_intL : K₀ ⊆ interior Lset := (Classical.choose_spec hex_L).2.1
  have hL_sub : Lset ⊆ chartStar.Φ '' V₁ := (Classical.choose_spec hex_L).2.2
  let O₁ : Set (ChartSpace n) := interior Lset
  have hclO₁_sub_L : closure O₁ ⊆ Lset :=
    closure_minimal interior_subset hL_comp.isClosed
  have hclO₁_comp : IsCompact (closure O₁) :=
    hL_comp.of_isClosed_subset isClosed_closure hclO₁_sub_L
  have hclO₁_sub_V₁ : closure O₁ ⊆ chartStar.Φ '' V₁ := hclO₁_sub_L.trans hL_sub
  have hex_η := exists_contDiff_cutoff_of_isCompact hclO₁_comp himg_V₁_open hclO₁_sub_V₁
  let η : ChartSpace n → ℝ := Classical.choose hex_η
  have hη_spec := Classical.choose_spec hex_η
  have hex_χ₀ := exists_contDiff_cutoff_of_isCompact hK₀_comp isOpen_interior hK₀_intL
  let χ₀ : ChartSpace n → ℝ := Classical.choose hex_χ₀
  have hχ₀_spec := Classical.choose_spec hex_χ₀
  have hex_χT := exists_contDiff_cutoff_of_isCompact chartStar.isCompact_image_clV
    chartStar.isOpen_image (Set.image_mono chartStar.clV_sub_W)
  let χTilde : ChartSpace n → ℝ := Classical.choose hex_χT
  have hχT_spec := Classical.choose_spec hex_χT
  exact
    { hz₀ := chart₀.hz₀
      isOpen_V := hV_open
      z₀_mem_V := hW₀_sub_V chart₀.z₀_mem_W
      V_sub_Nhd := hV_Nhd
      psc_V := hpsc_V
      hp_le := hp_le
      hq_pos := hq_pos
      hq_le := hq_le
      hδ₁ := hδ₁
      chartStar := chartStar
      W_sub_V := hW_sub_V
      c2_of_oneSided := hc2
      V₀ := V₀
      V₁ := V₁
      isOpen_V₀ := Metric.isOpen_ball
      isOpen_V₁ := Metric.isOpen_ball
      z₀_mem_V₀ := Metric.mem_ball_self (half_pos hr_pos)
      clV₀_sub_V₁ := hclV₀
      clV₁_sub_VStar := hclV₁
      O₁ := O₁
      isOpen_O₁ := isOpen_interior
      K₀_sub_O₁ := hK₀_intL
      compact_clO₁ := hclO₁_comp
      clO₁_sub_image_V₁ := hclO₁_sub_V₁
      η := η
      smooth_η := hη_spec.1
      compactSupport_η := hη_spec.2.1
      tsupport_η_sub := hη_spec.2.2.1
      η_nonneg := hη_spec.2.2.2.1
      η_le_one := hη_spec.2.2.2.2.1
      η_eq_one_on_clO₁ := hη_spec.2.2.2.2.2
      χ₀ := χ₀
      smooth_χ₀ := hχ₀_spec.1
      compactSupport_χ₀ := hχ₀_spec.2.1
      tsupport_χ₀_sub := hχ₀_spec.2.2.1
      χ₀_eq_one_on_K₀ := hχ₀_spec.2.2.2.2.2
      χTilde := χTilde
      smooth_χTilde := hχT_spec.1
      compactSupport_χTilde := hχT_spec.2.1
      tsupport_χTilde_sub := hχT_spec.2.2.1
      χTilde_eq_one_on_clVStar := hχT_spec.2.2.2.2.2
      dyadicCutoff := dyadic }

end thm22Setup

end SetupStructure

end Catlin.C87

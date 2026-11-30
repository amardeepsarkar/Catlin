import Catlin.Standard.DbarTheory.Hormander.PseudoconvexExhaustion
import Catlin.Standard.DbarTheory.W9Hormander
import Catlin.Standard.Psh.W9Psh
import Catlin.Standard.Calculus.SmoothUrysohn

/-!
# Catlin.Standard.DbarTheory.Hormander.PshRegularization

Connected-component polar separation, lower truncation, upper-semicontinuous inf-convolution
circle averaging, and smooth radial mollification of `EReal`-valued plurisubharmonic weights:

* `botCompSet` / `properCompSet`: split `Ω` into connected components where `φ ≡ ⊥` vs. where
  `φ` is proper plurisubharmonic (`split_ereal_psh_components`).
* `truncEReal k x`: lower truncation `max(x, -k)` with `truncEReal k ⊥ = -k`, preserving
  `IsERealPshOn` (`isERealPshOn_truncEReal`), decreasing in `k` (`antitone_truncEReal`), and
  satisfying `⨆ k, exp(-truncEReal k x) = exp(-x)` (`iSup_exp_neg_truncEReal`).
* `uscApprox`: Lipschitz continuous decreasing approximation of bounded USC functions on
  `[0, 2π]` (`uscApprox_properties`), upgrading `IsERealPshOn` to Lebesgue circle sub-mean-value
  (`circleAverage_le_of_isERealPshOn_trunc`).
* `radialBump`, `radialKernel`, `radialMollify`: explicit `S¹`-invariant `C^∞` mollifier from
  `SmoothUrysohn.stepCutoff`, producing smooth psh approximations `ψ k ν` on `U ν` with
  uniform upper bounds `M j` on `closure (U j)` (`exists_smooth_psh_approx`, target of
  `pf-p10-hormander-pshReg`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin

namespace Catlin.Standard.DbarTheory.Hormander.PshRegularization

/-! ### Core definitions -/

/-- Union of connected components of `Ω` on which `φ` is identically `⊥` (`-∞`). -/
def botCompSet {n : ℕ} (Ω : Set (Cn n)) (φ : Cn n → EReal) : Set (Cn n) :=
  {z ∈ Ω | ∀ w ∈ connectedComponentIn Ω z, φ w = ⊥}

/-- Union of connected components of `Ω` on which `φ` is not identically `⊥`. -/
def properCompSet {n : ℕ} (Ω : Set (Cn n)) (φ : Cn n → EReal) : Set (Cn n) :=
  {z ∈ Ω | ∃ w ∈ connectedComponentIn Ω z, φ w ≠ ⊥}

/-- Lower truncation of `x : EReal` at `-k : ℝ` (returning `0` at `⊤`). -/
noncomputable def truncEReal (k : ℝ) (x : EReal) : ℝ :=
  match x with
  | ⊥ => -k
  | ⊤ => 0
  | (r : ℝ) => max r (-k)

/-- Inf-convolution / sup-envelope `(m + 1)`-Lipschitz upper approximation of `u` on `S ⊆ ℝ`. -/
noncomputable def uscApprox (S : Set ℝ) (u : ℝ → ℝ) (m : ℕ) (θ : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ t ∈ S, y = u t - ((m : ℝ) + 1) * |θ - t|}

/-- Radial `C^∞` bump built from `SmoothUrysohn.stepCutoff`, supported in `Metric.ball 0 ε`. -/
noncomputable def radialBump {n : ℕ} (ε : ℝ) (x : Cn n) : ℝ :=
  Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff (2 * ‖x‖ ^ 2 / ε ^ 2)

/-- Normalized `S¹`-invariant `C^∞` radial mollification kernel at scale `ε > 0`. -/
noncomputable def radialKernel {n : ℕ} (ε : ℝ) (x : Cn n) : ℝ :=
  (∫ t : Cn n, radialBump ε t)⁻¹ * radialBump ε x

/-- Radial convolution mollification `(radialKernel ε) * v`. -/
noncomputable def radialMollify {n : ℕ} (ε : ℝ) (v : Cn n → ℝ) (x : Cn n) : ℝ :=
  ∫ t : Cn n, radialKernel ε t * v (x - t)

/-! ### Private helpers -/

private lemma truncEReal_eq_max_of_lt_top {k : ℝ} {x : EReal} (hx : x < ⊤) :
    (truncEReal k x : EReal) = max x ((-k : ℝ) : EReal) := by
  induction x with
  | bot =>
      change ((-k : ℝ) : EReal) = max ⊥ ((-k : ℝ) : EReal)
      simp
  | top => exact absurd hx (lt_irrefl _)
  | coe r =>
      change (max r (-k) : EReal) = max (r : EReal) ((-k : ℝ) : EReal)
      rw [EReal.coe_neg]

private lemma neg_le_truncEReal_of_lt_top {k : ℝ} {x : EReal} (hx : x < ⊤) :
    -k ≤ truncEReal k x := by
  rw [← EReal.coe_le_coe_iff, truncEReal_eq_max_of_lt_top hx]
  exact le_max_right _ _

private lemma le_truncEReal_of_lt_top {k : ℝ} {x : EReal} (hx : x < ⊤) :
    x ≤ (truncEReal k x : EReal) := by
  rw [truncEReal_eq_max_of_lt_top hx]
  exact le_max_left _ _

private lemma exists_bddAbove_of_upperSemicontinuousOn_isCompact {E : Type*} [TopologicalSpace E]
    {K : Set E} (hK : IsCompact K) {u : E → ℝ} (husc : UpperSemicontinuousOn u K) :
    ∃ M : ℝ, ∀ x ∈ K, u x ≤ M := by
  classical
  have h_ex : ∀ x ∈ K, ∃ m : ℕ, u x < (m : ℝ) := fun x _ => exists_nat_gt (u x)
  let mOf : E → ℕ := fun x =>
    if hx : x ∈ K then Classical.choose (h_ex x hx) else 0
  let V : E → Set E := fun x => {y : E | u y < (mOf x : ℝ)}
  have hV : ∀ x ∈ K, V x ∈ 𝓝[K] x := by
    intro x hx
    have hlt : u x < (mOf x : ℝ) := by
      dsimp only [mOf]
      split_ifs
      exact Classical.choose_spec (h_ex x hx)
    exact husc x hx _ hlt
  obtain ⟨t, _, hcov⟩ := hK.elim_nhdsWithin_subcover V hV
  refine ⟨(t.sup mOf : ℕ), fun x hx => ?_⟩
  rcases Set.mem_iUnion₂.mp (hcov hx) with ⟨y, hy, hxy⟩
  have hle : (mOf y : ℝ) ≤ ((t.sup mOf : ℕ) : ℝ) := Nat.cast_le.mpr (Finset.le_sup hy)
  exact (le_of_lt hxy).trans hle

private lemma mem_cthickening_two {n : ℕ} {K : Set (Cn n)} {ε : ℝ} (hε : 0 < ε)
    {x : Cn n} (hx : x ∈ Metric.cthickening ε K) {y : Cn n} (hy : dist y x ≤ ε) :
    y ∈ Metric.cthickening (2 * ε) K := by
  rw [Metric.cthickening_eq_biUnion_closedBall K hε.le] at hx
  simp only [Set.mem_iUnion, Metric.mem_closedBall, exists_prop] at hx
  obtain ⟨k, hk, hxk⟩ := hx
  rw [← Metric.cthickening_closure]
  refine Metric.mem_cthickening_of_dist_le y k (2 * ε) (closure K) hk ?_
  linarith [dist_triangle y x k]

private lemma cthickening_mono_radius {n : ℕ} {K : Set (Cn n)} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    Metric.cthickening r₁ K ⊆ Metric.cthickening r₂ K := by
  intro x hx
  rw [Metric.mem_cthickening_iff] at hx ⊢
  exact hx.trans (ENNReal.ofReal_le_ofReal hr)

private noncomputable def circleRot_linearIsometryEquiv {n : ℕ} (θ : ℝ) : Cn n ≃ₗᵢ[ℝ] Cn n :=
  let ζ : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  { toFun := fun t => ζ • t
    invFun := fun t => ζ⁻¹ • t
    left_inv := fun t => by simp [ζ, smul_smul, Complex.exp_ne_zero]
    right_inv := fun t => by simp [ζ, smul_smul, Complex.exp_ne_zero]
    map_add' := fun a b => smul_add ζ a b
    map_smul' := fun r a => by
      simp only [RingHom.id_apply]
      rw [← Complex.coe_smul, smul_smul, mul_comm, ← smul_smul, Complex.coe_smul]
    norm_map' := fun t => by
      change ‖ζ • t‖ = ‖t‖
      rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul] }

/-! ### 1. Connected-component separation of `{φ ≡ ⊥}` -/

theorem split_ereal_psh_components {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : CConvexGromov.IsPseudoconvex Ω) {φ : Cn n → EReal}
    (hφ : Standard.Psh.IsERealPshOn Ω φ) :
    IsOpen (botCompSet Ω φ) ∧
    IsOpen (properCompSet Ω φ) ∧
    Disjoint (botCompSet Ω φ) (properCompSet Ω φ) ∧
    botCompSet Ω φ ∪ properCompSet Ω φ = Ω ∧
    CConvexGromov.IsPseudoconvex (properCompSet Ω φ) ∧
    Standard.Psh.IsProperERealPshOn (properCompSet Ω φ) φ ∧
    ∀ {p q : ℕ} {f : PQForm n p q},
      MemWeightedL2Form Ω φ f → f =ᵐ[volume.restrict (botCompSet Ω φ)] 0 := by
  rcases hΩ with ⟨hΩ_open, p, hp_psh, hp_comp⟩
  have hbot_open : IsOpen (botCompSet Ω φ) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzΩ, hz_bot⟩
    refine Filter.mem_of_superset
      (hΩ_open.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzΩ)) fun y hy => ?_
    exact ⟨connectedComponentIn_subset Ω z hy,
      fun w hw => hz_bot w (connectedComponentIn_eq hy ▸ hw)⟩
  have hproper_open : IsOpen (properCompSet Ω φ) := by
    rw [isOpen_iff_mem_nhds]
    rintro z ⟨hzΩ, w, hw, hne⟩
    refine Filter.mem_of_superset
      (hΩ_open.connectedComponentIn.mem_nhds (mem_connectedComponentIn hzΩ)) fun y hy => ?_
    exact ⟨connectedComponentIn_subset Ω z hy, w,
      (connectedComponentIn_eq hy).symm ▸ hw, hne⟩
  have hdisj : Disjoint (botCompSet Ω φ) (properCompSet Ω φ) := by
    rw [Set.disjoint_left]
    rintro z ⟨_, hz_bot⟩ ⟨_, w, hw, hne⟩
    exact hne (hz_bot w hw)
  have hunion : botCompSet Ω φ ∪ properCompSet Ω φ = Ω := by
    ext z
    constructor
    · rintro (hz | hz) <;> exact hz.1
    · intro hzΩ
      by_cases h : ∀ w ∈ connectedComponentIn Ω z, φ w = ⊥
      · exact Or.inl ⟨hzΩ, h⟩
      · push Not at h
        exact Or.inr ⟨hzΩ, h⟩
  have hproper_sub : properCompSet Ω φ ⊆ Ω := fun _ hz => hz.1
  have hpc_proper : CConvexGromov.IsPseudoconvex (properCompSet Ω φ) := by
    refine ⟨hproper_open, p, hp_psh.mono hproper_sub, fun c => ?_⟩
    have h_eq : {z | z ∈ properCompSet Ω φ ∧ p z ≤ c} =
        {z | z ∈ Ω ∧ p z ≤ c} ∩ (botCompSet Ω φ)ᶜ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
      constructor
      · rintro ⟨hzp, hpc⟩
        exact ⟨⟨hzp.1, hpc⟩, fun hzb => Set.disjoint_left.mp hdisj hzb hzp⟩
      · rintro ⟨⟨hzΩ, hpc⟩, hnbot⟩
        have hmem : z ∈ botCompSet Ω φ ∪ properCompSet Ω φ := hunion.symm ▸ hzΩ
        rcases hmem with hbot | hprop
        · exact False.elim (hnbot hbot)
        · exact ⟨hprop, hpc⟩
    rw [h_eq]
    exact (hp_comp c).inter_right hbot_open.isClosed_compl
  have hproper_psh : Standard.Psh.IsProperERealPshOn (properCompSet Ω φ) φ := by
    refine ⟨hφ.mono hproper_sub, fun z hz => ?_⟩
    rcases hz with ⟨hzΩ, w, hw, hne⟩
    have hC_sub : connectedComponentIn Ω z ⊆ properCompSet Ω φ := fun y hy =>
      ⟨connectedComponentIn_subset Ω z hy, w, (connectedComponentIn_eq hy).symm ▸ hw, hne⟩
    have hC_sub' : connectedComponentIn Ω z ⊆ connectedComponentIn (properCompSet Ω φ) z :=
      isPreconnected_connectedComponentIn.subset_connectedComponentIn
        (mem_connectedComponentIn hzΩ) hC_sub
    exact ⟨w, hC_sub' hw, hne⟩
  refine ⟨hbot_open, hproper_open, hdisj, hunion, hpc_proper, hproper_psh, ?_⟩
  intro p q f ⟨hf_meas, hf_lt⟩
  have hbot_sub : botCompSet Ω φ ⊆ Ω := fun _ hz => hz.1
  have hbot_lt : (∫⁻ z in botCompSet Ω φ, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z)) < ⊤ :=
    (MeasureTheory.lintegral_mono' (Measure.restrict_mono hbot_sub le_rfl) le_rfl).trans_lt hf_lt
  have hf_meas_bot : AEStronglyMeasurable f (volume.restrict (botCompSet Ω φ)) :=
    hf_meas.mono_measure (Measure.restrict_mono hbot_sub le_rfl)
  have h_aem : AEMeasurable (fun z => ENNReal.ofReal (‖f z‖ ^ 2) * (⊤ : ENNReal))
      (volume.restrict (botCompSet Ω φ)) :=
    ((ENNReal.continuous_ofReal.measurable.comp (measurable_id.norm.pow_const 2)).comp_aemeasurable
      hf_meas_bot.aemeasurable).mul_const ⊤
  have h_eq_ae : (fun z => ENNReal.ofReal (‖f z‖ ^ 2) * (⊤ : ENNReal))
      =ᵐ[volume.restrict (botCompSet Ω φ)]
        (fun z => ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z)) := by
    filter_upwards [ae_restrict_mem hbot_open.measurableSet] with z hz
    have hbotz : φ z = ⊥ := hz.2 z (mem_connectedComponentIn hz.1)
    rw [hbotz, EReal.neg_bot, EReal.exp_top]
  rw [← lintegral_congr_ae h_eq_ae] at hbot_lt
  have h_lt_top := ae_lt_top' h_aem hbot_lt.ne
  filter_upwards [h_lt_top] with z hz
  by_contra hnz
  have hpos : 0 < ENNReal.ofReal (‖f z‖ ^ 2) :=
    ENNReal.ofReal_pos.mpr (sq_pos_of_pos (norm_pos_iff.mpr hnz))
  exact hz.ne (ENNReal.mul_top hpos.ne')

/-! ### 2. Truncation properties of `ψ_k z := truncEReal k (φ z)` -/

theorem isERealPshOn_truncEReal {n : ℕ} {Ω : Set (Cn n)}
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ) (k : ℕ) :
    Standard.Psh.IsERealPshOn Ω (fun z => (truncEReal k (φ z) : EReal)) := by
  refine ⟨?_, fun z _ => EReal.coe_lt_top _, ?_⟩
  · intro x hx y hlt
    dsimp only at hlt ⊢
    have hxt : φ x < ⊤ := hφ.2.1 x hx
    rw [truncEReal_eq_max_of_lt_top hxt] at hlt
    have h1 : φ x < y := lt_of_le_of_lt (le_max_left _ _) hlt
    have h2 : ((-(k : ℝ) : ℝ) : EReal) < y := lt_of_le_of_lt (le_max_right _ _) hlt
    filter_upwards [hφ.1 x hx y h1, self_mem_nhdsWithin] with z hz_lt hzΩ
    rw [truncEReal_eq_max_of_lt_top (hφ.2.1 z hzΩ)]
    exact max_lt hz_lt h2
  · intro a b hdisc g hg hmaj
    dsimp only
    have haΩ : a ∈ Ω := by simpa using hdisc 0 (by simp)
    rw [truncEReal_eq_max_of_lt_top (hφ.2.1 a haΩ)]
    refine max_le ?_ ?_
    · refine hφ.2.2 a b hdisc g hg fun θ hθ => ?_
      have hmem : a + Complex.exp ((θ : ℂ) * Complex.I) • b ∈ Ω :=
        hdisc _ (by rw [Complex.norm_exp_ofReal_mul_I])
      exact (le_truncEReal_of_lt_top (hφ.2.1 _ hmem)).trans (hmaj θ hθ)
    · rw [EReal.coe_le_coe_iff]
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hg_int : IntervalIntegrable g volume 0 (2 * Real.pi) :=
        ContinuousOn.intervalIntegrable_of_Icc hpi.le hg
      have hle : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), -(k : ℝ) ≤ g θ := fun θ hθ => by
        have hmem := hdisc (Complex.exp ((θ : ℂ) * Complex.I))
          (by rw [Complex.norm_exp_ofReal_mul_I])
        have h1 : ((-(k : ℝ) : ℝ) : EReal) ≤
            (truncEReal k (φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) : EReal) :=
          EReal.coe_le_coe_iff.mpr (neg_le_truncEReal_of_lt_top (hφ.2.1 _ hmem))
        exact EReal.coe_le_coe_iff.mp (h1.trans (hmaj θ hθ))
      have hint := intervalIntegral.integral_mono_on hpi.le intervalIntegrable_const hg_int hle
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      have hmul := mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr hpi.le)
      rwa [inv_mul_cancel_left₀ hpi.ne'] at hmul

theorem antitone_truncEReal (x : EReal) :
    Antitone (fun k : ℕ => truncEReal k x) := by
  intro k₁ k₂ hk
  have hk_real : (k₁ : ℝ) ≤ (k₂ : ℝ) := Nat.cast_le.mpr hk
  induction x with
  | bot =>
      change -(k₂ : ℝ) ≤ -(k₁ : ℝ)
      linarith
  | top =>
      change (0 : ℝ) ≤ 0
      rfl
  | coe r =>
      change max r (-(k₂ : ℝ)) ≤ max r (-(k₁ : ℝ))
      exact max_le_max le_rfl (neg_le_neg hk_real)

theorem iSup_exp_neg_truncEReal {x : EReal} (hx : x < ⊤) :
    (⨆ k : ℕ, EReal.exp (-(truncEReal k x : EReal))) = EReal.exp (-x) := by
  induction x with
  | bot =>
      change (⨆ k : ℕ, EReal.exp (-((-(k : ℝ) : ℝ) : EReal))) = EReal.exp (-⊥)
      rw [EReal.neg_bot, EReal.exp_top]
      have heq : ∀ k : ℕ, EReal.exp (-((-(k : ℝ) : ℝ) : EReal)) = ENNReal.ofReal (Real.exp (k : ℝ)) := by
        intro k
        rw [← EReal.coe_neg, neg_neg, EReal.exp_coe]
      simp_rw [heq]
      by_contra hne
      set S := ⨆ k : ℕ, ENNReal.ofReal (Real.exp (k : ℝ))
      obtain ⟨k, hk⟩ := exists_nat_gt S.toReal
      have h1 : S.toReal < Real.exp (k : ℝ) :=
        hk.trans_le (by linarith [Real.add_one_le_exp (k : ℝ)])
      have h2 : S < ENNReal.ofReal (Real.exp (k : ℝ)) := by
        rw [← ENNReal.ofReal_toReal hne]
        exact (ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr h1
      exact (le_iSup (fun m : ℕ => ENNReal.ofReal (Real.exp (m : ℝ))) k).not_gt h2
  | top => exact absurd hx (lt_irrefl _)
  | coe r =>
      obtain ⟨k₀, hk₀⟩ := exists_nat_ge (-r)
      refine le_antisymm (iSup_le fun k => ?_) (le_iSup_of_le k₀ ?_)
      · rw [EReal.exp_le_exp_iff, EReal.neg_le_neg_iff]
        exact le_truncEReal_of_lt_top (EReal.coe_lt_top r)
      · have heq : truncEReal k₀ (r : EReal) = r := by
          change max r (-(k₀ : ℝ)) = r
          exact max_eq_left (by linarith)
        rw [heq]

/-! ### 3. Inf-convolution upgrade to Lebesgue circle sub-mean-value -/

theorem uscApprox_properties {u : ℝ → ℝ} {S : Set ℝ} (hS : S = Set.Icc 0 (2 * Real.pi))
    (husc : UpperSemicontinuousOn u S) {k M : ℝ} (hbdd : ∀ θ ∈ S, -k ≤ u θ ∧ u θ ≤ M) :
    (∀ m θ, θ ∈ S → u θ ≤ uscApprox S u m θ ∧ uscApprox S u m θ ≤ M) ∧
    (∀ m, Continuous (uscApprox S u m)) ∧
    (∀ θ ∈ S, Filter.Tendsto (fun m => uscApprox S u m θ) Filter.atTop (𝓝 (u θ))) := by
  have h0S : (0 : ℝ) ∈ S := by rw [hS]; exact ⟨le_rfl, by positivity⟩
  let A : ℕ → ℝ → Set ℝ := fun m θ => {y : ℝ | ∃ t ∈ S, y = u t - ((m : ℝ) + 1) * |θ - t|}
  have hne : ∀ m θ, (A m θ).Nonempty :=
    fun m θ => ⟨u 0 - ((m : ℝ) + 1) * |θ - 0|, 0, h0S, rfl⟩
  have hbdd_set : ∀ m θ, BddAbove (A m θ) := fun m θ =>
    ⟨M, by
      rintro y ⟨t, ht, rfl⟩
      have hut := (hbdd t ht).2
      have hnn : 0 ≤ ((m : ℝ) + 1) * |θ - t| := by positivity
      linarith⟩
  have hbound : ∀ m θ, θ ∈ S → u θ ≤ uscApprox S u m θ ∧ uscApprox S u m θ ≤ M := by
    intro m θ hθ
    refine ⟨le_csSup (hbdd_set m θ) ⟨θ, hθ, by simp⟩, csSup_le (hne m θ) ?_⟩
    rintro y ⟨t, ht, rfl⟩
    have hut := (hbdd t ht).2
    have hnn : 0 ≤ ((m : ℝ) + 1) * |θ - t| := by positivity
    linarith
  have hcont : ∀ m, Continuous (uscApprox S u m) := by
    intro m
    have hle : ∀ θ₁ θ₂ : ℝ,
        uscApprox S u m θ₁ ≤ uscApprox S u m θ₂ + ((m : ℝ) + 1) * |θ₁ - θ₂| := by
      intro θ₁ θ₂
      refine csSup_le (hne m θ₁) ?_
      rintro y ⟨t, ht, rfl⟩
      have htri : |θ₂ - t| ≤ |θ₁ - t| + |θ₁ - θ₂| := by
        calc |θ₂ - t| = |(θ₁ - t) - (θ₁ - θ₂)| := by ring_nf
          _ ≤ |θ₁ - t| + |θ₁ - θ₂| := abs_sub _ _
      have hsup : u t - ((m : ℝ) + 1) * |θ₂ - t| ≤ uscApprox S u m θ₂ :=
        le_csSup (hbdd_set m θ₂) ⟨t, ht, rfl⟩
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
      nlinarith
    rw [Metric.continuous_iff]
    intro x ε hε
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    refine ⟨ε / ((m : ℝ) + 1), div_pos hε hm_pos, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h1 := hle y x
    have h2 := hle x y
    rw [abs_sub_comm x y] at h2
    have hmul : ((m : ℝ) + 1) * |y - x| < ε := by
      rwa [lt_div_iff₀' hm_pos] at hy
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨hbound, hcont, ?_⟩
  intro θ hθ
  rw [Metric.tendsto_atTop]
  intro ε hε
  have husc' : ∀ᶠ t in 𝓝[S] θ, u t < u θ + ε / 2 := husc θ hθ (u θ + ε / 2) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff_ball] at husc'
  obtain ⟨δ, hδ_pos, hδ⟩ := husc'
  obtain ⟨N, hN⟩ := exists_nat_gt ((M - u θ) / δ)
  refine ⟨N, fun m hm => ?_⟩
  have hle_m : uscApprox S u m θ ≤ u θ + ε / 2 := by
    refine csSup_le (hne m θ) ?_
    rintro y ⟨t, ht, rfl⟩
    by_cases hdist : dist t θ < δ
    · have hut := hδ t hdist ht
      have hnn : 0 ≤ ((m : ℝ) + 1) * |θ - t| := by positivity
      linarith
    · rw [not_lt, Real.dist_eq, abs_sub_comm] at hdist
      have hm_ge : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      have h1 : (M - u θ) / δ < (m : ℝ) + 1 := lt_of_lt_of_le hN (by linarith)
      have h2 : M - u θ < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ_pos).mp h1
      have h3 : ((m : ℝ) + 1) * δ ≤ ((m : ℝ) + 1) * |θ - t| :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      have huM : u t ≤ M := (hbdd t ht).2
      linarith
  have hge_m : u θ ≤ uscApprox S u m θ := (hbound m θ hθ).1
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

private lemma upperSemicontinuousOn_truncEReal_real {n : ℕ} {U : Set (Cn n)}
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn U φ) (k : ℕ) :
    UpperSemicontinuousOn (fun z => truncEReal k (φ z)) U := by
  intro x hx r hlt
  have h_ev := (isERealPshOn_truncEReal hφ k).1 x hx (r : EReal) (EReal.coe_lt_coe_iff.mpr hlt)
  exact h_ev.mono fun z hz => EReal.coe_lt_coe_iff.mp hz

theorem circleAverage_le_of_isERealPshOn_trunc {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn U φ) (k : ℕ)
    {a b : Cn n} (hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ U) :
    truncEReal k (φ a) ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        truncEReal k (φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) := by
  let _ := hU
  let S : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  let γ : ℝ → Cn n := fun θ => a + Complex.exp ((θ : ℂ) * Complex.I) • b
  let u : ℝ → ℝ := fun θ => truncEReal k (φ (γ θ))
  have husc_trunc := upperSemicontinuousOn_truncEReal_real hφ k
  have husc_u : UpperSemicontinuousOn u S := by
    intro θ _ r hlt
    have hγθ := CConvexGromov.circleDiscMap_mem hdisc θ
    have hγ_tend : Filter.Tendsto γ (𝓝[S] θ) (𝓝[U] (γ θ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within γ
        ((CConvexGromov.continuous_circleDiscMap a b).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)
        (Filter.Eventually.of_forall fun t => CConvexGromov.circleDiscMap_mem hdisc t)
    exact hγ_tend.eventually (husc_trunc (γ θ) hγθ r hlt)
  obtain ⟨M, hM⟩ := exists_bddAbove_of_upperSemicontinuousOn_isCompact isCompact_Icc husc_u
  have hbdd : ∀ θ ∈ S, -(k : ℝ) ≤ u θ ∧ u θ ≤ M := fun θ hθ =>
    ⟨neg_le_truncEReal_of_lt_top (hφ.2.1 _ (CConvexGromov.circleDiscMap_mem hdisc θ)), hM θ hθ⟩
  obtain ⟨hbound, hcont, hlim⟩ := uscApprox_properties (S := S) rfl husc_u hbdd
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hφ_trunc := isERealPshOn_truncEReal hφ k
  have hstep : ∀ m : ℕ, truncEReal k (φ a) ≤
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), uscApprox S u m θ := by
    intro m
    have h_ineq := hφ_trunc.2.2 a b hdisc (uscApprox S u m) (hcont m).continuousOn fun θ hθ =>
      EReal.coe_le_coe_iff.mpr (hbound m θ hθ).1
    have h_real := EReal.coe_le_coe_iff.mp h_ineq
    rwa [intervalIntegral.integral_of_le hpi.le] at h_real
  let μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
  have : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  let B : ℝ := max (|-(k : ℝ)|) (|M|)
  have h_tend : Filter.Tendsto
      (fun m : ℕ => ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), uscApprox S u m θ)
      Filter.atTop
      (𝓝 (∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), u θ)) := by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun m => (hcont m).aestronglyMeasurable) (integrable_const B) ?_ ?_
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      have hθS : θ ∈ S := Set.Ioc_subset_Icc_self hθ
      have hlo : -(k : ℝ) ≤ uscApprox S u m θ := (hbdd θ hθS).1.trans (hbound m θ hθS).1
      have hhi : uscApprox S u m θ ≤ M := (hbound m θ hθS).2
      rw [Real.norm_eq_abs, abs_le]
      have hkB : -B ≤ -(k : ℝ) := by
        have : |-(k : ℝ)| ≤ B := le_max_left _ _
        linarith [neg_abs_le (-(k : ℝ))]
      have hMB : M ≤ B := (le_abs_self M).trans (le_max_right _ _)
      exact ⟨hkB.trans hlo, hhi.trans hMB⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hlim θ (Set.Ioc_subset_Icc_self hθ)
  have h_lim_le : truncEReal k (φ a) ≤
      (2 * Real.pi)⁻¹ * ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), u θ := by
    refine ge_of_tendsto ((tendsto_const_nhds (x := (2 * Real.pi)⁻¹)).mul h_tend) ?_
    exact Filter.Eventually.of_forall hstep
  rwa [← intervalIntegral.integral_of_le hpi.le] at h_lim_le

/-! ### 4. Radial `C^∞` mollification & preservation of psh + upper bounds -/

theorem radialKernel_properties {n : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (radialKernel (n := n) ε) ∧
    HasCompactSupport (radialKernel (n := n) ε) ∧
    Function.support (radialKernel (n := n) ε) ⊆ Metric.ball 0 ε ∧
    (∀ x, 0 ≤ radialKernel (n := n) ε x) ∧
    (∫ x, radialKernel (n := n) ε x) = 1 ∧
    (∀ (θ : ℝ) (x : Cn n),
      radialKernel (n := n) ε (Complex.exp ((θ : ℂ) * Complex.I) • x) =
        radialKernel (n := n) ε x) := by
  have hbump_cd : ContDiff ℝ ∞ (radialBump (n := n) ε) :=
    Catlin.Standard.Calculus.SmoothUrysohn.contDiff_stepCutoff.comp
      ((contDiff_const.mul (contDiff_norm_sq ℝ)).div_const (ε ^ 2))
  have hbump_nonneg : ∀ x : Cn n, 0 ≤ radialBump (n := n) ε x :=
    fun _ => Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_nonneg _
  have hbump_supp_sub : Function.support (radialBump (n := n) ε) ⊆ Metric.ball 0 ε := by
    intro x hx
    rw [Function.mem_support] at hx
    have hlt : 2 * ‖x‖ ^ 2 / ε ^ 2 < 2 := by
      by_contra hge
      push Not at hge
      exact hx (Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_eq_zero_of_two_le hge)
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hsq : ‖x‖ ^ 2 < ε ^ 2 := by
      rw [div_lt_iff₀ hε2] at hlt
      linarith
    rw [Metric.mem_ball, dist_zero_right]
    nlinarith [norm_nonneg x]
  have hbump_comp : HasCompactSupport (radialBump (n := n) ε) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
      (hbump_supp_sub.trans Metric.ball_subset_closedBall)
  have hbump_zero : radialBump (n := n) ε 0 = 1 := by
    have harg : 2 * ‖(0 : Cn n)‖ ^ 2 / ε ^ 2 = 0 := by simp
    rw [radialBump, harg]
    exact Catlin.Standard.Calculus.SmoothUrysohn.stepCutoff_eq_one_of_le_one (by norm_num)
  have hbump_int_pos : 0 < ∫ t : Cn n, radialBump (n := n) ε t :=
    hbump_cd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      hbump_comp hbump_nonneg (by rw [hbump_zero]; exact one_ne_zero)
  have hkern_cd : ContDiff ℝ ∞ (radialKernel (n := n) ε) :=
    contDiff_const.mul hbump_cd
  have hkern_supp : Function.support (radialKernel (n := n) ε) ⊆ Metric.ball 0 ε := by
    intro x hx
    rw [Function.mem_support, radialKernel] at hx
    exact hbump_supp_sub (right_ne_zero_of_mul hx)
  have hkern_comp : HasCompactSupport (radialKernel (n := n) ε) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 ε)
      (hkern_supp.trans Metric.ball_subset_closedBall)
  have hkern_nonneg : ∀ x : Cn n, 0 ≤ radialKernel (n := n) ε x := fun x =>
    mul_nonneg (inv_nonneg.mpr hbump_int_pos.le) (hbump_nonneg x)
  have hkern_int : (∫ x : Cn n, radialKernel (n := n) ε x) = 1 := by
    simp only [radialKernel]
    rw [MeasureTheory.integral_const_mul, inv_mul_cancel₀ hbump_int_pos.ne']
  have hkern_rot : ∀ (θ : ℝ) (x : Cn n),
      radialKernel (n := n) ε (Complex.exp ((θ : ℂ) * Complex.I) • x) =
        radialKernel (n := n) ε x := by
    intro θ x
    simp [radialKernel, radialBump, norm_smul, Complex.norm_exp_ofReal_mul_I]
  exact ⟨hkern_cd, hkern_comp, hkern_supp, hkern_nonneg, hkern_int, hkern_rot⟩

private lemma measurable_and_bounded_indicator_truncEReal {n : ℕ} {Ω : Set (Cn n)}
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ) (k : ℕ)
    {K₂ : Set (Cn n)} (hK₂_comp : IsCompact K₂) (hK₂_sub : K₂ ⊆ Ω) :
    let v := K₂.indicator (fun z => truncEReal k (φ z))
    Measurable v ∧ ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Cn n, ‖v x‖ ≤ B := by
  intro v
  have husc_u : UpperSemicontinuousOn (fun z => truncEReal k (φ z)) K₂ :=
    (upperSemicontinuousOn_truncEReal_real hφ k).mono hK₂_sub
  have hK₂_meas : MeasurableSet K₂ := hK₂_comp.isClosed.measurableSet
  have hv_meas : Measurable v := by
    apply measurable_of_Iio
    intro b
    obtain ⟨w, hw_open, hw_eq⟩ :=
      upperSemicontinuousOn_iff_preimage_Iio.mp husc_u b
    have hmeas_inter : MeasurableSet (K₂ ∩ (fun z => truncEReal k (φ z)) ⁻¹' Set.Iio b) := by
      rw [hw_eq]
      exact hK₂_meas.inter hw_open.measurableSet
    by_cases hb : 0 < b
    · have hpre : v ⁻¹' Set.Iio b =
          K₂ᶜ ∪ (K₂ ∩ (fun z => truncEReal k (φ z)) ⁻¹' Set.Iio b) := by
        ext z
        by_cases hz : z ∈ K₂
        · simp [v, hz]
        · simp [v, hz, hb]
      rw [hpre]
      exact hK₂_meas.compl.union hmeas_inter
    · have hpre : v ⁻¹' Set.Iio b = K₂ ∩ (fun z => truncEReal k (φ z)) ⁻¹' Set.Iio b := by
        ext z
        by_cases hz : z ∈ K₂
        · simp [v, hz]
        · simp [v, hz, hb]
      rw [hpre]
      exact hmeas_inter
  obtain ⟨M₀, hM₀⟩ := exists_bddAbove_of_upperSemicontinuousOn_isCompact hK₂_comp husc_u
  let B : ℝ := max (|-(k : ℝ)|) (|M₀|)
  have hv_bdd : ∀ x : Cn n, ‖v x‖ ≤ B := by
    intro x
    by_cases hx : x ∈ K₂
    · dsimp only [v]
      rw [Set.indicator_of_mem hx, Real.norm_eq_abs, abs_le]
      have hlo : -(k : ℝ) ≤ truncEReal k (φ x) :=
        neg_le_truncEReal_of_lt_top (hφ.2.1 x (hK₂_sub hx))
      have hhi : truncEReal k (φ x) ≤ M₀ := hM₀ x hx
      have hkB : -B ≤ -(k : ℝ) := by
        have : |-(k : ℝ)| ≤ B := le_max_left _ _
        linarith [neg_abs_le (-(k : ℝ))]
      have hMB : M₀ ≤ B := (le_abs_self M₀).trans (le_max_right _ _)
      exact ⟨hkB.trans hlo, hhi.trans hMB⟩
    · dsimp only [v]
      rw [Set.indicator_of_notMem hx, norm_zero]
      exact le_trans (abs_nonneg _) (le_max_left _ _)
  exact ⟨hv_meas, B, le_trans (abs_nonneg _) (le_max_left _ _), hv_bdd⟩

private lemma integrable_indicator_truncEReal {n : ℕ} {Ω : Set (Cn n)}
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ) (k : ℕ)
    {K₂ : Set (Cn n)} (hK₂_comp : IsCompact K₂) (hK₂_sub : K₂ ⊆ Ω) :
    Integrable (K₂.indicator (fun z => truncEReal k (φ z))) volume := by
  let v := K₂.indicator (fun z => truncEReal k (φ z))
  obtain ⟨hv_meas, B, _, hv_bdd⟩ :=
    measurable_and_bounded_indicator_truncEReal hφ k hK₂_comp hK₂_sub
  have hK₂_meas : MeasurableSet K₂ := hK₂_comp.isClosed.measurableSet
  have hv_int_K₂ : IntegrableOn v K₂ volume := by
    have : IsFiniteMeasure (volume.restrict K₂) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hK₂_comp.measure_lt_top⟩
    exact (integrable_const B).mono' hv_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hv_bdd)
  have hv_ind : K₂.indicator v = v := by
    ext x
    by_cases hx : x ∈ K₂ <;> simp [v, hx]
  change Integrable v volume
  rw [← hv_ind]
  exact (integrable_indicator_iff hK₂_meas).mpr hv_int_K₂

theorem radialMollify_smooth_psh_ge {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ) (k : ℕ)
    {K : Set (Cn n)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    (hKD : Metric.cthickening (2 * ε) K ⊆ Ω) :
    let K₂ := Metric.cthickening (2 * ε) K
    let v := K₂.indicator (fun z => truncEReal k (φ z))
    let ψ := radialMollify ε v
    ContDiff ℝ ∞ ψ ∧
    (∀ x ∈ Metric.cthickening ε K, truncEReal k (φ x) ≤ ψ x) ∧
    (∀ x ∈ Metric.cthickening ε K, ∀ M : ℝ,
      (∀ y ∈ K₂, truncEReal 0 (φ y) ≤ M) → -(k : ℝ) ≤ ψ x ∧ ψ x ≤ M) ∧
    (∀ a b : Cn n, (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ Metric.cthickening ε K) →
      ψ a ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ψ (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) := by
  intro K₂ v ψ
  have hK₂_comp : IsCompact K₂ := hK.cthickening
  obtain ⟨hv_meas, B, _, hv_bdd⟩ :=
    measurable_and_bounded_indicator_truncEReal hφ k hK₂_comp hKD
  have hv_int : Integrable v volume :=
    integrable_indicator_truncEReal hφ k hK₂_comp hKD
  obtain ⟨hkern_cd, hkern_comp, hkern_supp, hkern_nonneg, hkern_int_eq, hkern_rot⟩ :=
    radialKernel_properties (n := n) hε
  have hkern_int : Integrable (radialKernel (n := n) ε) volume :=
    hkern_cd.continuous.integrable_of_hasCompactSupport hkern_comp
  have hψ_cd : ContDiff ℝ ∞ ψ := by
    change ContDiff ℝ ∞
      (MeasureTheory.convolution (radialKernel (n := n) ε) v (ContinuousLinearMap.lsmul ℝ ℝ) volume)
    exact hkern_comp.contDiff_convolution_left _ hkern_cd hv_int.locallyIntegrable
  have hψ_ge : ∀ x ∈ Metric.cthickening ε K, truncEReal k (φ x) ≤ ψ x := by
    intro x hx
    let νθ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have : IsFiniteMeasure νθ := by dsimp [νθ]; infer_instance
    let f : Cn n → ℝ → ℝ :=
      fun t θ => radialKernel (n := n) ε t * v (x - Complex.exp ((θ : ℂ) * Complex.I) • t)
    have hf_meas : Measurable (Function.uncurry f) := by
      have h1 : Measurable (fun z : Cn n × ℝ => radialKernel (n := n) ε z.1) :=
        (hkern_cd.continuous.comp continuous_fst).measurable
      have h2 : Measurable (fun z : Cn n × ℝ =>
          v (x - Complex.exp ((z.2 : ℂ) * Complex.I) • z.1)) :=
        hv_meas.comp (Continuous.measurable (by fun_prop))
      exact h1.mul h2
    have hf_int : Integrable (Function.uncurry f) (volume.prod νθ) := by
      have hdom : Integrable (fun z : Cn n × ℝ => radialKernel (n := n) ε z.1 * B)
          (volume.prod νθ) :=
        hkern_int.mul_prod (integrable_const B)
      refine hdom.mono' hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      simp only [Function.uncurry, f, norm_mul, Real.norm_of_nonneg (hkern_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hv_bdd _) (hkern_nonneg _)
    have hpt : ∀ t : Cn n, radialKernel (n := n) ε t * truncEReal k (φ x) ≤
        (2 * Real.pi)⁻¹ * ∫ θ, f t θ ∂νθ := by
      intro t
      by_cases ht : radialKernel (n := n) ε t = 0
      · simp [f, ht]
      · have htn : ‖t‖ < ε := by
          have := hkern_supp ht
          rwa [Metric.mem_ball, dist_zero_right] at this
        have hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → x + ζ • (-t) ∈ K₂ := by
          intro ζ hζ
          refine mem_cthickening_two hε hx ?_
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg]
          exact (mul_le_of_le_one_left (norm_nonneg t) hζ).trans htn.le
        have havg := circleAverage_le_of_isERealPshOn_trunc hΩ hφ k (a := x) (b := -t)
          (fun ζ hζ => hKD (hdisc ζ hζ))
        have hθ_eq : ∀ θ : ℝ,
            truncEReal k (φ (x + Complex.exp ((θ : ℂ) * Complex.I) • (-t))) =
              v (x - Complex.exp ((θ : ℂ) * Complex.I) • t) := by
          intro θ
          have hm := hdisc (Complex.exp ((θ : ℂ) * Complex.I))
            (by rw [Complex.norm_exp_ofReal_mul_I])
          have he : x + Complex.exp ((θ : ℂ) * Complex.I) • (-t) =
              x - Complex.exp ((θ : ℂ) * Complex.I) • t := by
            rw [smul_neg, sub_eq_add_neg]
          dsimp only [v]
          rw [← he, Set.indicator_of_mem hm]
        have havg' : truncEReal k (φ x) ≤ (2 * Real.pi)⁻¹ *
            ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
              truncEReal k (φ (x + Complex.exp ((θ : ℂ) * Complex.I) • (-t))) := by
          rwa [intervalIntegral.integral_of_le (by positivity)] at havg
        have havg'' : truncEReal k (φ x) ≤ (2 * Real.pi)⁻¹ *
            ∫ θ, v (x - Complex.exp ((θ : ℂ) * Complex.I) • t) ∂νθ := by
          refine havg'.trans_eq ?_
          dsimp only [νθ]
          congr 1
          exact integral_congr_ae (Filter.Eventually.of_forall hθ_eq)
        calc radialKernel (n := n) ε t * truncEReal k (φ x)
            ≤ radialKernel (n := n) ε t * ((2 * Real.pi)⁻¹ *
                ∫ θ, v (x - Complex.exp ((θ : ℂ) * Complex.I) • t) ∂νθ) :=
              mul_le_mul_of_nonneg_left havg'' (hkern_nonneg t)
          _ = (2 * Real.pi)⁻¹ * ∫ θ, f t θ ∂νθ := by
              simp only [f]
              rw [MeasureTheory.integral_const_mul]
              ring
    have hL_int : Integrable (fun t : Cn n => radialKernel (n := n) ε t * truncEReal k (φ x))
        volume := hkern_int.mul_const _
    have hR_int : Integrable (fun t : Cn n => (2 * Real.pi)⁻¹ * ∫ θ, f t θ ∂νθ) volume :=
      hf_int.integral_prod_left.const_mul _
    have h_int_mono := integral_mono hL_int hR_int hpt
    rw [MeasureTheory.integral_mul_const, hkern_int_eq, one_mul] at h_int_mono
    rw [MeasureTheory.integral_const_mul, integral_integral_swap hf_int] at h_int_mono
    have h_inner_eq : ∀ θ : ℝ, (∫ t : Cn n, f t θ) = ψ x := by
      intro θ
      let R := circleRot_linearIsometryEquiv (n := n) θ
      have h_comp := R.measurePreserving.integral_comp' (f := R.toMeasurableEquiv)
        (fun t => radialKernel (n := n) ε t * v (x - t))
      calc (∫ t : Cn n, f t θ)
          = ∫ t : Cn n, radialKernel (n := n) ε (R t) * v (x - R t) := by
              refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
              dsimp [f, R, circleRot_linearIsometryEquiv]
              rw [hkern_rot]
        _ = ψ x := h_comp
    have h_outer_eq : (2 * Real.pi)⁻¹ * ∫ θ, (∫ t : Cn n, f t θ) ∂νθ = ψ x := by
      simp_rw [h_inner_eq]
      dsimp [νθ]
      rw [← intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, inv_mul_cancel_left₀ (by positivity)]
    exact h_int_mono.trans_eq h_outer_eq
  have hψ_bounds : ∀ x ∈ Metric.cthickening ε K, ∀ M : ℝ,
      (∀ y ∈ K₂, truncEReal 0 (φ y) ≤ M) → -(k : ℝ) ≤ ψ x ∧ ψ x ≤ M := by
    intro x hx M hM
    have hv_int_x : Integrable (fun t : Cn n => radialKernel (n := n) ε t * v (x - t)) volume :=
      hkern_int.mul_bdd (hv_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => hv_bdd _)
    have h_pt : ∀ t : Cn n,
        radialKernel (n := n) ε t * (-(k : ℝ)) ≤ radialKernel (n := n) ε t * v (x - t) ∧
          radialKernel (n := n) ε t * v (x - t) ≤ radialKernel (n := n) ε t * M := by
      intro t
      by_cases ht : radialKernel (n := n) ε t = 0
      · simp [ht]
      · have htn : ‖t‖ < ε := by
          have := hkern_supp ht
          rwa [Metric.mem_ball, dist_zero_right] at this
        have hmem : x - t ∈ K₂ := by
          refine mem_cthickening_two hε hx ?_
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact htn.le
        have hv_eq : v (x - t) = truncEReal k (φ (x - t)) := Set.indicator_of_mem hmem _
        have hlo : -(k : ℝ) ≤ v (x - t) := by
          rw [hv_eq]
          exact neg_le_truncEReal_of_lt_top (hφ.2.1 _ (hKD hmem))
        have hhi : v (x - t) ≤ M := by
          rw [hv_eq]
          exact (antitone_truncEReal (φ (x - t)) (Nat.zero_le k)).trans (by simpa using hM _ hmem)
        exact ⟨mul_le_mul_of_nonneg_left hlo (hkern_nonneg t),
          mul_le_mul_of_nonneg_left hhi (hkern_nonneg t)⟩
    have h1 := integral_mono (hkern_int.mul_const (-(k : ℝ))) hv_int_x fun t => (h_pt t).1
    have h2 := integral_mono hv_int_x (hkern_int.mul_const M) fun t => (h_pt t).2
    rw [MeasureTheory.integral_mul_const, hkern_int_eq, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  have hψ_psh : ∀ a b : Cn n,
      (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ Metric.cthickening ε K) →
      ψ a ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ψ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) := by
    intro a b hab
    let νθ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))
    have : IsFiniteMeasure νθ := by dsimp [νθ]; infer_instance
    let f : Cn n → ℝ → ℝ :=
      fun t θ => radialKernel (n := n) ε t * v (a + Complex.exp ((θ : ℂ) * Complex.I) • b - t)
    have hf_meas : Measurable (Function.uncurry f) := by
      have h1 : Measurable (fun z : Cn n × ℝ => radialKernel (n := n) ε z.1) :=
        (hkern_cd.continuous.comp continuous_fst).measurable
      have h2 : Measurable (fun z : Cn n × ℝ =>
          v (a + Complex.exp ((z.2 : ℂ) * Complex.I) • b - z.1)) :=
        hv_meas.comp (Continuous.measurable (by fun_prop))
      exact h1.mul h2
    have hf_int : Integrable (Function.uncurry f) (volume.prod νθ) := by
      have hdom : Integrable (fun z : Cn n × ℝ => radialKernel (n := n) ε z.1 * B)
          (volume.prod νθ) :=
        hkern_int.mul_prod (integrable_const B)
      refine hdom.mono' hf_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
      simp only [Function.uncurry, f, norm_mul, Real.norm_of_nonneg (hkern_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hv_bdd _) (hkern_nonneg _)
    have hpt : ∀ t : Cn n, radialKernel (n := n) ε t * v (a - t) ≤
        (2 * Real.pi)⁻¹ * ∫ θ, f t θ ∂νθ := by
      intro t
      by_cases ht : radialKernel (n := n) ε t = 0
      · simp [f, ht]
      · have htn : ‖t‖ < ε := by
          have := hkern_supp ht
          rwa [Metric.mem_ball, dist_zero_right] at this
        have hdisc : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (a - t) + ζ • b ∈ K₂ := by
          intro ζ hζ
          refine mem_cthickening_two hε (hab ζ hζ) ?_
          rw [dist_eq_norm]
          have h1 : a - t + ζ • b - (a + ζ • b) = -t := by abel
          rw [h1, norm_neg]
          exact htn.le
        have hpsh := circleAverage_le_of_isERealPshOn_trunc hΩ hφ k (a := a - t) (b := b)
          (fun ζ hζ => hKD (hdisc ζ hζ))
        have h0 : v (a - t) = truncEReal k (φ (a - t)) := by
          have h1 := hdisc 0 (by simp)
          rw [zero_smul, add_zero] at h1
          exact Set.indicator_of_mem h1 _
        have hθ : ∀ θ : ℝ, v (a + Complex.exp ((θ : ℂ) * Complex.I) • b - t) =
            truncEReal k (φ (a - t + Complex.exp ((θ : ℂ) * Complex.I) • b)) := by
          intro θ
          have hm := hdisc (Complex.exp ((θ : ℂ) * Complex.I))
            (by rw [Complex.norm_exp_ofReal_mul_I])
          have he : a + Complex.exp ((θ : ℂ) * Complex.I) • b - t =
              a - t + Complex.exp ((θ : ℂ) * Complex.I) • b := by abel
          rw [he]
          exact Set.indicator_of_mem hm _
        simp only [f]
        simp_rw [hθ]
        rw [MeasureTheory.integral_const_mul, h0, ← intervalIntegral.integral_of_le (by positivity)]
        calc radialKernel (n := n) ε t * truncEReal k (φ (a - t))
            ≤ radialKernel (n := n) ε t * ((2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
                truncEReal k (φ (a - t + Complex.exp ((θ : ℂ) * Complex.I) • b))) :=
              mul_le_mul_of_nonneg_left hpsh (hkern_nonneg t)
          _ = _ := by ring
    have hL_int : Integrable (fun t : Cn n => radialKernel (n := n) ε t * v (a - t)) volume :=
      hkern_int.mul_bdd (hv_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => hv_bdd _)
    have hR_int : Integrable (fun t : Cn n => ∫ θ, f t θ ∂νθ) volume := hf_int.integral_prod_left
    have h1 : (∫ t, radialKernel (n := n) ε t * v (a - t)) ≤
        ∫ t, (2 * Real.pi)⁻¹ * ∫ θ, f t θ ∂νθ :=
      integral_mono hL_int (hR_int.const_mul _) hpt
    rw [MeasureTheory.integral_const_mul, integral_integral_swap hf_int] at h1
    rw [intervalIntegral.integral_of_le (by positivity)]
    change ψ a ≤ _
    have h2 : (∫ θ, ∫ t, f t θ ∂volume ∂νθ) =
        ∫ θ in Set.Ioc 0 (2 * Real.pi), ψ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) := by
      dsimp [νθ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      rfl
    rw [← h2]
    exact h1
  exact ⟨hψ_cd, hψ_ge, hψ_bounds, hψ_psh⟩

/-! ### 5. Exhaustion-adapted regularization theorem (`pf-p10-hormander-pshReg`) -/

/-- Smooth plurisubharmonic regularization of an `EReal`-valued plurisubharmonic function `φ`
adapted to an exhaustion `U ν ⋐ U (ν + 1) ⋐ Ω`, with uniform upper bounds `M j` on `closure (U j)`
and pointwise convergence `ψ k ν z → truncEReal k (φ z)` as `ν → ∞`. -/
theorem exists_smooth_psh_approx {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    {U : ℕ → Set (Cn n)} (hU_open : ∀ ν, IsOpen (U ν))
    (hU_bdd : ∀ ν, Bornology.IsBounded (U ν))
    (hU_sub : ∀ ν, closure (U ν) ⊆ U (ν + 1) ∧ closure (U ν) ⊆ Ω) :
    ∃ (ψ : ℕ → ℕ → Cn n → ℝ) (M : ℕ → ℝ),
      (∀ (k ν : ℕ), ContDiff ℝ ∞ (ψ k ν)) ∧
      (∀ (k ν : ℕ), CConvexGromov.IsContinuousPSH (U ν) (ψ k ν)) ∧
      (∀ (k ν : ℕ), ∀ z ∈ U ν, truncEReal k (φ z) ≤ ψ k ν z) ∧
      (∀ (j k ν : ℕ), j ≤ ν → ∀ z ∈ closure (U j), -(k : ℝ) ≤ ψ k ν z ∧ ψ k ν z ≤ M j) ∧
      (∀ (k : ℕ), ∀ z ∈ (⋃ ν, U ν),
        Filter.Tendsto (fun ν => ψ k ν z) Filter.atTop (𝓝 (truncEReal k (φ z)))) := by
  classical
  have hU_mono : Monotone U :=
    monotone_nat_of_le_succ fun ν => subset_closure.trans (hU_sub ν).1
  have hr_ex : ∀ i : ℕ, ∃ r : ℝ, 0 < r ∧ Metric.cthickening r (closure (U i)) ⊆ U (i + 1) :=
    fun i => (Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded
      (hU_bdd i)).exists_cthickening_subset_open (hU_open (i + 1)) (hU_sub i).1
  let r : ℕ → ℝ := fun i => Classical.choose (hr_ex i)
  have hr_pos : ∀ i : ℕ, 0 < r i := fun i => (Classical.choose_spec (hr_ex i)).1
  have hr_sub : ∀ i : ℕ, Metric.cthickening (r i) (closure (U i)) ⊆ U (i + 1) :=
    fun i => (Classical.choose_spec (hr_ex i)).2
  let ε : ℕ → ℝ := Nat.rec (min 1 (r 0 / 3))
    fun ν prev => min prev (min (1 / ((ν : ℝ) + 2)) (r (ν + 1) / 3))
  have hε_pos : ∀ ν : ℕ, 0 < ε ν := by
    intro ν
    induction ν with
    | zero => exact lt_min zero_lt_one (div_pos (hr_pos 0) (by norm_num))
    | succ ν ih =>
        exact lt_min ih (lt_min (by positivity) (div_pos (hr_pos (ν + 1)) (by norm_num)))
  have hε_anti : Antitone ε :=
    antitone_nat_of_succ_le fun ν => min_le_left _ _
  have hε_inv : ∀ ν : ℕ, ε ν ≤ 1 / ((ν : ℝ) + 1) := by
    intro ν
    induction ν with
    | zero =>
        simp only [ε, Nat.cast_zero, zero_add, div_one]
        exact min_le_left _ _
    | succ ν _ =>
        have h1 : ε (ν + 1) ≤ min (1 / ((ν : ℝ) + 2)) (r (ν + 1) / 3) := min_le_right _ _
        have h2 : ε (ν + 1) ≤ 1 / ((ν : ℝ) + 2) := h1.trans (min_le_left _ _)
        have h_eq : (1 : ℝ) / ((ν : ℝ) + 2) = 1 / (((ν + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          ring_nf
        exact h2.trans_eq h_eq
  have hε_r : ∀ ν : ℕ, 2 * ε ν < r ν := by
    intro ν
    induction ν with
    | zero =>
        have h1 : ε 0 ≤ r 0 / 3 := min_le_right _ _
        linarith [hr_pos 0]
    | succ ν _ =>
        have h1 : ε (ν + 1) ≤ r (ν + 1) / 3 :=
          (min_le_right _ _).trans (min_le_right _ _)
        linarith [hr_pos (ν + 1)]
  have hK₂_sub : ∀ ν : ℕ, Metric.cthickening (2 * ε ν) (closure (U ν)) ⊆ Ω := by
    intro ν
    exact (cthickening_mono_radius (hε_r ν).le).trans ((hr_sub ν).trans
      (subset_closure.trans (hU_sub (ν + 1)).2))
  let ψ : ℕ → ℕ → Cn n → ℝ := fun k ν =>
    radialMollify (ε ν)
      ((Metric.cthickening (2 * ε ν) (closure (U ν))).indicator (fun z => truncEReal k (φ z)))
  have hM_ex : ∀ j : ℕ, ∃ M : ℝ, ∀ y ∈ closure (U (j + 1)), truncEReal 0 (φ y) ≤ M := fun j =>
    exists_bddAbove_of_upperSemicontinuousOn_isCompact
      (Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded (hU_bdd (j + 1)))
      (by simpa using (upperSemicontinuousOn_truncEReal_real hφ 0).mono (hU_sub (j + 1)).2)
  let M : ℕ → ℝ := fun j => Classical.choose (hM_ex j)
  have hM_bound : ∀ j : ℕ, ∀ y ∈ closure (U (j + 1)), truncEReal 0 (φ y) ≤ M j :=
    fun j => Classical.choose_spec (hM_ex j)
  have hreg : ∀ (k ν : ℕ),
      ContDiff ℝ ∞ (ψ k ν) ∧
      (∀ x ∈ Metric.cthickening (ε ν) (closure (U ν)), truncEReal k (φ x) ≤ ψ k ν x) ∧
      (∀ x ∈ Metric.cthickening (ε ν) (closure (U ν)), ∀ M₀ : ℝ,
        (∀ y ∈ Metric.cthickening (2 * ε ν) (closure (U ν)), truncEReal 0 (φ y) ≤ M₀) →
          -(k : ℝ) ≤ ψ k ν x ∧ ψ k ν x ≤ M₀) ∧
      (∀ a b : Cn n,
        (∀ ζ : ℂ, ‖ζ‖ ≤ 1 → a + ζ • b ∈ Metric.cthickening (ε ν) (closure (U ν))) →
        ψ k ν a ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ψ k ν (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) :=
    fun k ν => radialMollify_smooth_psh_ge hΩ hφ k
      (Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded (hU_bdd ν))
      (hε_pos ν) (hK₂_sub ν)
  refine ⟨ψ, M, fun k ν => (hreg k ν).1, ?_, ?_, ?_, ?_⟩
  · intro k ν
    refine ⟨(hreg k ν).1.continuous.continuousOn, fun a b hdisc => ?_⟩
    exact (hreg k ν).2.2.2 a b fun ζ hζ =>
      Metric.self_subset_cthickening _ (subset_closure (hdisc ζ hζ))
  · intro k ν z hz
    exact (hreg k ν).2.1 z (Metric.self_subset_cthickening _ (subset_closure hz))
  · intro j k ν hjν z hz
    let K₂ := Metric.cthickening (2 * ε ν) (closure (U ν))
    let v := K₂.indicator (fun w => truncEReal k (φ w))
    have hK₂_comp : IsCompact K₂ :=
      (Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded (hU_bdd ν)).cthickening
    obtain ⟨hv_meas, _, _, hv_bdd⟩ :=
      measurable_and_bounded_indicator_truncEReal hφ k hK₂_comp (hK₂_sub ν)
    obtain ⟨hkern_cd, hkern_comp, hkern_supp, hkern_nonneg, hkern_int_eq, _⟩ :=
      radialKernel_properties (n := n) (hε_pos ν)
    have hkern_int : Integrable (radialKernel (n := n) (ε ν)) volume :=
      hkern_cd.continuous.integrable_of_hasCompactSupport hkern_comp
    have hv_int_z : Integrable (fun t : Cn n => radialKernel (n := n) (ε ν) t * v (z - t)) volume :=
      hkern_int.mul_bdd (hv_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => hv_bdd _)
    have hzν : z ∈ Metric.cthickening (ε ν) (closure (U ν)) :=
      Metric.self_subset_cthickening _ (closure_mono (hU_mono hjν) hz)
    have h_pt : ∀ t : Cn n,
        radialKernel (n := n) (ε ν) t * (-(k : ℝ)) ≤
          radialKernel (n := n) (ε ν) t * v (z - t) ∧
        radialKernel (n := n) (ε ν) t * v (z - t) ≤
          radialKernel (n := n) (ε ν) t * M j := by
      intro t
      by_cases ht : radialKernel (n := n) (ε ν) t = 0
      · simp [ht]
      · have htn : ‖t‖ < ε ν := by
          have := hkern_supp ht
          rwa [Metric.mem_ball, dist_zero_right] at this
        have hmem_K₂ : z - t ∈ K₂ := by
          refine mem_cthickening_two (hε_pos ν) hzν ?_
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact htn.le
        have hmem_Uj1 : z - t ∈ closure (U (j + 1)) := by
          have hdist_r : dist (z - t) z ≤ r j := by
            rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
            exact htn.le.trans ((hε_anti hjν).trans (by linarith [hε_r j, hε_pos j]))
          have hmem_rj : z - t ∈ Metric.cthickening (r j) (closure (U j)) :=
            Metric.mem_cthickening_of_dist_le (z - t) z (r j) (closure (U j)) hz hdist_r
          exact subset_closure (hr_sub j hmem_rj)
        have hv_eq : v (z - t) = truncEReal k (φ (z - t)) := Set.indicator_of_mem hmem_K₂ _
        have hlo : -(k : ℝ) ≤ v (z - t) := by
          rw [hv_eq]
          exact neg_le_truncEReal_of_lt_top (hφ.2.1 _ (hK₂_sub ν hmem_K₂))
        have hhi : v (z - t) ≤ M j := by
          rw [hv_eq]
          exact (antitone_truncEReal (φ (z - t)) (Nat.zero_le k)).trans
            (by simpa using hM_bound j _ hmem_Uj1)
        exact ⟨mul_le_mul_of_nonneg_left hlo (hkern_nonneg t),
          mul_le_mul_of_nonneg_left hhi (hkern_nonneg t)⟩
    have h1 := integral_mono (hkern_int.mul_const (-(k : ℝ))) hv_int_z fun t => (h_pt t).1
    have h2 := integral_mono hv_int_z (hkern_int.mul_const (M j)) fun t => (h_pt t).2
    rw [MeasureTheory.integral_mul_const, hkern_int_eq, one_mul] at h1 h2
    exact ⟨h1, h2⟩
  · intro k z hz
    rw [Set.mem_iUnion] at hz
    obtain ⟨ν₀, hzν₀⟩ := hz
    have hzΩ : z ∈ Ω := (hU_sub ν₀).2 (subset_closure hzν₀)
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have husc_z : ∀ᶠ w in 𝓝 z, truncEReal k (φ w) < truncEReal k (φ z) + δ / 2 := by
      have h_within := upperSemicontinuousOn_truncEReal_real hφ k z hzΩ
        (truncEReal k (φ z) + δ / 2) (by linarith)
      rwa [hΩ.nhdsWithin_eq hzΩ] at h_within
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.eventually_nhds_iff_ball.mp husc_z
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ρ)
    refine ⟨max ν₀ N₀, fun ν hν => ?_⟩
    have hν₀ : ν₀ ≤ ν := (le_max_left _ _).trans hν
    have hN₀_le : N₀ ≤ ν := (le_max_right _ _).trans hν
    have hzν : z ∈ U ν := hU_mono hν₀ hzν₀
    have hlo : truncEReal k (φ z) ≤ ψ k ν z :=
      (hreg k ν).2.1 z (Metric.self_subset_cthickening _ (subset_closure hzν))
    have hε_lt_ρ : ε ν < ρ := by
      have h1 : 1 / ρ < (ν : ℝ) + 1 :=
        lt_of_lt_of_le hN₀ (by exact_mod_cast Nat.le_succ_of_le hN₀_le)
      have h2 : 1 / ((ν : ℝ) + 1) < ρ := by
        have h1' : 1 < ((ν : ℝ) + 1) * ρ := (div_lt_iff₀ hρ_pos).mp h1
        exact (div_lt_iff₀ (by positivity : (0 : ℝ) < (ν : ℝ) + 1)).mpr (by linarith)
      exact (hε_inv ν).trans_lt h2
    let K₂ := Metric.cthickening (2 * ε ν) (closure (U ν))
    let v := K₂.indicator (fun w => truncEReal k (φ w))
    have hK₂_comp : IsCompact K₂ :=
      (Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded (hU_bdd ν)).cthickening
    obtain ⟨hv_meas, _, _, hv_bdd⟩ :=
      measurable_and_bounded_indicator_truncEReal hφ k hK₂_comp (hK₂_sub ν)
    obtain ⟨hkern_cd, hkern_comp, hkern_supp, hkern_nonneg, hkern_int_eq, _⟩ :=
      radialKernel_properties (n := n) (hε_pos ν)
    have hkern_int : Integrable (radialKernel (n := n) (ε ν)) volume :=
      hkern_cd.continuous.integrable_of_hasCompactSupport hkern_comp
    have hv_int_z : Integrable (fun t : Cn n => radialKernel (n := n) (ε ν) t * v (z - t)) volume :=
      hkern_int.mul_bdd (hv_meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => hv_bdd _)
    have h_pt_hi : ∀ t : Cn n,
        radialKernel (n := n) (ε ν) t * v (z - t) ≤
          radialKernel (n := n) (ε ν) t * (truncEReal k (φ z) + δ / 2) := by
      intro t
      by_cases ht : radialKernel (n := n) (ε ν) t = 0
      · simp [ht]
      · have htn : ‖t‖ < ε ν := by
          have := hkern_supp ht
          rwa [Metric.mem_ball, dist_zero_right] at this
        have hmem_K₂ : z - t ∈ K₂ := by
          refine mem_cthickening_two (hε_pos ν)
            (Metric.self_subset_cthickening _ (subset_closure hzν)) ?_
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact htn.le
        have hmem_ball : z - t ∈ Metric.ball z ρ := by
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact htn.trans hε_lt_ρ
        have hv_eq : v (z - t) = truncEReal k (φ (z - t)) := Set.indicator_of_mem hmem_K₂ _
        have hle : v (z - t) ≤ truncEReal k (φ z) + δ / 2 := by
          rw [hv_eq]
          exact (hρ_ball _ hmem_ball).le
        exact mul_le_mul_of_nonneg_left hle (hkern_nonneg t)
    have hhi := integral_mono hv_int_z (hkern_int.mul_const (truncEReal k (φ z) + δ / 2)) h_pt_hi
    rw [MeasureTheory.integral_mul_const, hkern_int_eq, one_mul] at hhi
    change ψ k ν z ≤ truncEReal k (φ z) + δ / 2 at hhi
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end Catlin.Standard.DbarTheory.Hormander.PshRegularization

import Catlin.Standard.DbarTheory.Hormander.SmoothPshSolve
import Catlin.Standard.DbarTheory.Hormander.PshRegularization

/-!
# Catlin.Standard.DbarTheory.Hormander.LimitSolve

Compact exhaustion and weight-regularization weak/monotone limit assembly proving Hörmander's
weighted `L²` existence theorem (`Catlin.Cited.w9Hormander`):

* `PQL2On K p q` and `restrictPQL2On`: Hilbert space of `(p, q)`-forms in `L²(K)` on compact
  exhaustion sets `K ⊆ Ω`.
* `exists_weak_subseq_of_bounded` and `exists_diagonal_weak_subseq`: Hilbert-space weak
  sequential compactness and Cantor diagonal weak-subsequence extraction.
* `patch_weak_limits`: shell-by-shell patching of diagonal weak `L²(K_j)` limits into a global
  `u ∈ L²_{(p, q), loc}(Ω)`.
* `isDistributionalDbar_of_weak_exhaustion` and `weighted_lintegral_le_of_dct_weak_limit`:
  passage of `∂̄ u_m = f` and weighted `L²` bounds through weak limits with dominated weight
  convergence.
* `hormander_ereal_proper` and `hormander_ereal_full`: proper and general `EReal`-valued
  plurisubharmonic Hörmander solvability (target of `pf-p10-hormander-limitSolve` and
  `rm-w9Hormander`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin

namespace Catlin.Standard.DbarTheory.Hormander.LimitSolve

/-! ### Core definitions -/

/-- Hilbert space `L²_{(p, q)}(K)` on a subset `K ⊆ ℂⁿ` equipped with Lebesgue measure
`volume.restrict K`. -/
abbrev PQL2On {n : ℕ} (K : Set (Cn n)) (p q : ℕ) : Type :=
  PiLp 2 (fun _ : FormIdx n p q => Lp (α := Cn n) ℂ 2 (volume.restrict K))

private theorem memLp_restrict_coeff_aux {n p q : ℕ} (K : Set (Cn n))
    (u : PQForm n p q) (hu : IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hm : AEStronglyMeasurable u (volume.restrict K)) (IJ : FormIdx n p q) :
    MemLp (fun z => PQForm.coeff u IJ.1 IJ.2 z) 2 (volume.restrict K) := by
  have hproj : Continuous (fun v : FormFiber n p q => FormFiber.coeff v IJ.1 IJ.2) :=
    PiLp.continuous_apply 2 (fun _ => ℂ) IJ
  have hm_ij : AEStronglyMeasurable (fun z => PQForm.coeff u IJ.1 IJ.2 z) (volume.restrict K) :=
    hproj.comp_aestronglyMeasurable hm
  refine (memLp_two_iff_integrable_sq_norm hm_ij).mpr ?_
  refine hu.mono' (hm_ij.norm.pow 2) (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), FormFiber.norm_sq_eq (u z)]
  have h1 : ‖FormFiber.coeff (u z) IJ.1 IJ.2‖ ^ 2 ≤
      ∑ J' : MultiIdx n q, ‖FormFiber.coeff (u z) IJ.1 J'‖ ^ 2 :=
    Finset.single_le_sum (f := fun J' : MultiIdx n q => ‖FormFiber.coeff (u z) IJ.1 J'‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ IJ.2)
  have h2 : (∑ J' : MultiIdx n q, ‖FormFiber.coeff (u z) IJ.1 J'‖ ^ 2) ≤
      ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q, ‖FormFiber.coeff (u z) I' J'‖ ^ 2 :=
    Finset.single_le_sum
      (f := fun I' : MultiIdx n p => ∑ J' : MultiIdx n q, ‖FormFiber.coeff (u z) I' J'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ IJ.1)
  exact h1.trans h2

/-- Restrict a `(p, q)`-form `u` that is measurable and square-integrable on `K` into
`PQL2On K p q`. -/
noncomputable def restrictPQL2On {n p q : ℕ} (K : Set (Cn n)) (_hK : MeasurableSet K)
    (u : PQForm n p q) (hu : IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hm : AEStronglyMeasurable u (volume.restrict K)) : PQL2On K p q :=
  WithLp.toLp 2 fun IJ =>
    (memLp_restrict_coeff_aux K u hu hm IJ).toLp (fun z => PQForm.coeff u IJ.1 IJ.2 z)

/-! ### Private `PQL2On` helpers -/

private lemma lp_norm_sq_eq_integral {n : ℕ} {μ : Measure (Cn n)}
    (g : Lp (α := Cn n) ℂ 2 μ) :
    ‖g‖ ^ 2 = ∫ x, ‖((g : Lp (α := Cn n) ℂ 2 μ) : Cn n → ℂ) x‖ ^ 2 ∂μ := by
  have hinner : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := by
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [← hinner, MeasureTheory.L2.inner_def]
  have hre : (∫ x, ⟪(g : Cn n → ℂ) x, (g : Cn n → ℂ) x⟫_ℂ ∂μ).re =
      ∫ x, (⟪(g : Cn n → ℂ) x, (g : Cn n → ℂ) x⟫_ℂ).re ∂μ :=
    (Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner g g)).symm
  rw [hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

private lemma norm_sq_restrictPQL2On {n p q : ℕ} (K : Set (Cn n)) (hK : MeasurableSet K)
    (u : PQForm n p q) (hu : IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hm : AEStronglyMeasurable u (volume.restrict K)) :
    ‖restrictPQL2On K hK u hu hm‖ ^ 2 = ∫ z in K, ‖u z‖ ^ 2 := by
  have hterm : ∀ IJ : FormIdx n p q,
      ‖(restrictPQL2On K hK u hu hm).ofLp IJ‖ ^ 2 =
        ∫ z in K, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by
    intro IJ
    have hmem := memLp_restrict_coeff_aux K u hu hm IJ
    change ‖hmem.toLp (fun z => PQForm.coeff u IJ.1 IJ.2 z)‖ ^ 2 = _
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem] with z hz
    rw [hz]
  have hint : ∀ IJ : FormIdx n p q,
      IntegrableOn (fun z => ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2) K volume := fun IJ =>
    (memLp_two_iff_integrable_sq_norm
      ((PiLp.continuous_apply 2 (fun _ => ℂ) IJ).comp_aestronglyMeasurable hm)).mp
      (memLp_restrict_coeff_aux K u hu hm IJ)
  have hnorm_sum : (fun z => ‖u z‖ ^ 2) =
      fun z => ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 := by
    funext z
    rw [FormFiber.norm_sq_eq,
      ← Fintype.sum_prod_type' (fun I J => ‖FormFiber.coeff (u z) I J‖ ^ 2)]
    rfl
  calc ‖restrictPQL2On K hK u hu hm‖ ^ 2
      = ∑ IJ : FormIdx n p q, ‖(restrictPQL2On K hK u hu hm).ofLp IJ‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
    _ = ∑ IJ : FormIdx n p q, ∫ z in K, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 :=
        Finset.sum_congr rfl fun IJ _ => hterm IJ
    _ = ∫ z in K, ∑ IJ : FormIdx n p q, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 :=
        (integral_finsetSum Finset.univ fun IJ _ => hint IJ).symm
    _ = ∫ z in K, ‖u z‖ ^ 2 := by rw [hnorm_sum]

private lemma inner_conj_symm_restrictPQL2On {n p q : ℕ} (K : Set (Cn n)) (hK : MeasurableSet K)
    (u : PQForm n p q) (hu : IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hm : AEStronglyMeasurable u (volume.restrict K))
    (w : PQL2On K p q) :
    ⟪w, restrictPQL2On K hK u hu hm⟫_ℂ =
      ∑ IJ : FormIdx n p q,
        ∫ z in K, star (((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z) *
          PQForm.coeff u IJ.1 IJ.2 z := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun IJ _ => ?_
  change ⟪w.ofLp IJ,
      (memLp_restrict_coeff_aux K u hu hm IJ).toLp (fun z => PQForm.coeff u IJ.1 IJ.2 z)⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_restrict_coeff_aux K u hu hm IJ)] with z hz
  rw [hz, RCLike.inner_apply, starRingEnd_apply, mul_comm]

private lemma memLp_restrict_mono {n : ℕ} {K₁ K₂ : Set (Cn n)} (hsub : K₁ ⊆ K₂)
    (f : Lp (α := Cn n) ℂ 2 (volume.restrict K₂)) :
    MemLp (f : Cn n → ℂ) 2 (volume.restrict K₁) :=
  (Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)

private lemma memLp_indicator_extend {n : ℕ} {K₁ K₂ : Set (Cn n)}
    (hsub : K₁ ⊆ K₂) (hK₁ : MeasurableSet K₁)
    (f : Lp (α := Cn n) ℂ 2 (volume.restrict K₁)) :
    MemLp (K₁.indicator (f : Cn n → ℂ)) 2 (volume.restrict K₂) := by
  have hsm : AEStronglyMeasurable (K₁.indicator (f : Cn n → ℂ)) (volume.restrict K₂) :=
    ((Lp.stronglyMeasurable f).indicator hK₁).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq_norm hsm).mpr ?_
  have hsq_int : IntegrableOn (fun z => ‖(f : Cn n → ℂ) z‖ ^ 2) K₁ (volume.restrict K₂) := by
    change Integrable (fun z => ‖(f : Cn n → ℂ) z‖ ^ 2) ((volume.restrict K₂).restrict K₁)
    rw [Measure.restrict_restrict hK₁, Set.inter_eq_left.mpr hsub]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have heq : (fun z => ‖K₁.indicator (f : Cn n → ℂ) z‖ ^ 2) =
      K₁.indicator (fun z => ‖(f : Cn n → ℂ) z‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ K₁ <;> simp [hz]
  rw [heq]
  exact (integrable_indicator_iff hK₁).mpr hsq_int

private noncomputable def restrictPQL2Sub {n p q : ℕ} {K₁ K₂ : Set (Cn n)}
    (hsub : K₁ ⊆ K₂) (v : PQL2On K₂ p q) : PQL2On K₁ p q :=
  WithLp.toLp 2 fun IJ =>
    (memLp_restrict_mono hsub (v.ofLp IJ)).toLp (v.ofLp IJ : Cn n → ℂ)

private noncomputable def extendZeroPQL2 {n p q : ℕ} {K₁ K₂ : Set (Cn n)}
    (hsub : K₁ ⊆ K₂) (hK₁ : MeasurableSet K₁) (w : PQL2On K₁ p q) : PQL2On K₂ p q :=
  WithLp.toLp 2 fun IJ =>
    (memLp_indicator_extend hsub hK₁ (w.ofLp IJ)).toLp (K₁.indicator (w.ofLp IJ : Cn n → ℂ))

private lemma inner_extendZeroPQL2 {n p q : ℕ} {K₁ K₂ : Set (Cn n)}
    (hsub : K₁ ⊆ K₂) (hK₁ : MeasurableSet K₁)
    (v : PQL2On K₂ p q) (w : PQL2On K₁ p q) :
    ⟪v, extendZeroPQL2 hsub hK₁ w⟫_ℂ = ⟪restrictPQL2Sub hsub v, w⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun IJ _ => ?_
  change ⟪v.ofLp IJ, (memLp_indicator_extend hsub hK₁ (w.ofLp IJ)).toLp _⟫_ℂ =
    ⟪(memLp_restrict_mono hsub (v.ofLp IJ)).toLp _, w.ofLp IJ⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  have hL : (∫ z in K₂, ⟪((v.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K₂)) : Cn n → ℂ) z,
      (((memLp_indicator_extend hsub hK₁ (w.ofLp IJ)).toLp
        (K₁.indicator (w.ofLp IJ : Cn n → ℂ)) :
        Lp (α := Cn n) ℂ 2 (volume.restrict K₂)) : Cn n → ℂ) z⟫_ℂ) =
      ∫ z in K₂, K₁.indicator (fun z =>
        ⟪((v.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K₂)) : Cn n → ℂ) z,
          ((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K₁)) : Cn n → ℂ) z⟫_ℂ) z := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_indicator_extend hsub hK₁ (w.ofLp IJ))] with z hz
    rw [hz]
    by_cases hz1 : z ∈ K₁
    · simp [hz1]
    · simp [hz1]
  have hR : (∫ z in K₁, ⟪(((memLp_restrict_mono hsub (v.ofLp IJ)).toLp
        (v.ofLp IJ : Cn n → ℂ) : Lp (α := Cn n) ℂ 2 (volume.restrict K₁)) : Cn n → ℂ) z,
      ((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K₁)) : Cn n → ℂ) z⟫_ℂ) =
      ∫ z in K₁, ⟪((v.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K₂)) : Cn n → ℂ) z,
        ((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K₁)) : Cn n → ℂ) z⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_restrict_mono hsub (v.ofLp IJ))] with z hz
    rw [hz]
  rw [hL, hR, setIntegral_indicator hK₁, Set.inter_eq_right.mpr hsub]

private lemma restrictPQL2Sub_restrictPQL2On {n p q : ℕ} {K₁ K₂ : Set (Cn n)}
    (hsub : K₁ ⊆ K₂) (hK₁ : MeasurableSet K₁) (hK₂ : MeasurableSet K₂)
    (u : PQForm n p q)
    (hu₂ : IntegrableOn (fun z => ‖u z‖ ^ 2) K₂ volume)
    (hm₂ : AEStronglyMeasurable u (volume.restrict K₂))
    (hu₁ : IntegrableOn (fun z => ‖u z‖ ^ 2) K₁ volume)
    (hm₁ : AEStronglyMeasurable u (volume.restrict K₁)) :
    restrictPQL2Sub hsub (restrictPQL2On K₂ hK₂ u hu₂ hm₂) =
      restrictPQL2On K₁ hK₁ u hu₁ hm₁ := by
  ext IJ : 1
  rw [MeasureTheory.Lp.ext_iff]
  change (((memLp_restrict_mono hsub _).toLp _ :
      Lp (α := Cn n) ℂ 2 (volume.restrict K₁)) : Cn n → ℂ) =ᵐ[volume.restrict K₁]
    (((memLp_restrict_coeff_aux K₁ u hu₁ hm₁ IJ).toLp _ :
      Lp (α := Cn n) ℂ 2 (volume.restrict K₁)) : Cn n → ℂ)
  have h1 := MemLp.coeFn_toLp (memLp_restrict_mono hsub
    ((memLp_restrict_coeff_aux K₂ u hu₂ hm₂ IJ).toLp (fun z => PQForm.coeff u IJ.1 IJ.2 z)))
  have h2 := ae_restrict_of_ae_restrict_of_subset hsub
    (MemLp.coeFn_toLp (memLp_restrict_coeff_aux K₂ u hu₂ hm₂ IJ))
  have h3 := MemLp.coeFn_toLp (memLp_restrict_coeff_aux K₁ u hu₁ hm₁ IJ)
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  dsimp only [restrictPQL2On]
  rw [hz1, hz2, hz3]

/-! ### 1. Hilbert-space weak sequential compactness & Cantor diagonalization -/

theorem exists_weak_subseq_of_bounded {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : ℕ → H) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ k : ℕ, ‖x k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (x_lim : H), StrictMono φ ∧
      ∀ w : H, Filter.Tendsto (fun k : ℕ => ⟪x (φ k), w⟫_ℂ) Filter.atTop (𝓝 ⟪x_lim, w⟫_ℂ) := by
  classical
  have h_ex : ∀ (m : ℕ) (ψ : {ψ : ℕ → ℕ // StrictMono ψ}),
      ∃ (c : ℂ) (σ : ℕ → ℕ), StrictMono σ ∧
        Filter.Tendsto (fun k => ⟪x (ψ.1 (σ k)), x m⟫_ℂ) Filter.atTop (𝓝 c) := by
    intro m ψ
    have hmem : ∀ k : ℕ, ⟪x (ψ.1 k), x m⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (M * ‖x m‖) := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖⟪x (ψ.1 k), x m⟫_ℂ‖
          ≤ ‖x (ψ.1 k)‖ * ‖x m‖ := norm_inner_le_norm _ _
        _ ≤ M * ‖x m‖ := mul_le_mul_of_nonneg_right (hbdd (ψ.1 k)) (norm_nonneg _)
    obtain ⟨c, _, σ, hσ, ht⟩ := (isCompact_closedBall (0 : ℂ) (M * ‖x m‖)).tendsto_subseq hmem
    exact ⟨c, σ, hσ, ht⟩
  let c_step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → ℂ :=
    fun m ψ => Classical.choose (h_ex m ψ)
  let σ_step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → ℕ → ℕ :=
    fun m ψ => Classical.choose (Classical.choose_spec (h_ex m ψ))
  have hσ_spec : ∀ (m : ℕ) (ψ : {ψ : ℕ → ℕ // StrictMono ψ}),
      StrictMono (σ_step m ψ) ∧
        Filter.Tendsto (fun k => ⟪x (ψ.1 (σ_step m ψ k)), x m⟫_ℂ)
          Filter.atTop (𝓝 (c_step m ψ)) :=
    fun m ψ => Classical.choose_spec (Classical.choose_spec (h_ex m ψ))
  let Φ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m ψ => ⟨ψ.1 ∘ σ_step m ψ, ψ.2.comp (hσ_spec m ψ).1⟩
  have h_tail : ∀ {m j : ℕ}, m ≤ j → ∀ k : ℕ, ∃ r : ℕ, k ≤ r ∧ (Φ j).1 k = (Φ m).1 r := by
    intro m j hmj
    induction hmj with
    | refl => exact fun k => ⟨k, le_rfl, rfl⟩
    | @step j _ ih =>
        intro k
        obtain ⟨r, hr, heq⟩ := ih (σ_step j (Φ j) k)
        exact ⟨r, ((hσ_spec j (Φ j)).1.id_le k).trans hr, heq⟩
  let φ : ℕ → ℕ := fun k => (Φ k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (Φ k).1 k < (Φ k).1 (σ_step k (Φ k) (k + 1))
    exact (Φ k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) ((hσ_spec k (Φ k)).1.id_le (k + 1)))
  have hφ_xm : ∀ m : ℕ, ∃ c : ℂ,
      Filter.Tendsto (fun k => ⟪x (φ k), x m⟫_ℂ) Filter.atTop (𝓝 c) := by
    intro m
    refine ⟨c_step m (Φ m), Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hσ_spec m (Φ m)).2 ε hε
    refine ⟨max N (m + 1), fun k hk => ?_⟩
    obtain ⟨r, hr, heq⟩ := h_tail (le_trans (le_max_right N (m + 1)) hk) k
    have hNr : N ≤ r := le_trans (le_max_left N (m + 1)) (le_trans hk hr)
    change dist ⟪x ((Φ k).1 k), x m⟫_ℂ (c_step m (Φ m)) < ε
    rw [heq]
    exact hN r hNr
  let W : Submodule ℂ H :=
    { carrier := {w : H | ∃ c : ℂ,
        Filter.Tendsto (fun k => ⟪x (φ k), w⟫_ℂ) Filter.atTop (𝓝 c)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ =>
        ⟨c₁ + c₂, by simpa [inner_add_right] using hc₁.add hc₂⟩
      smul_mem' := fun a _ ⟨c, hc⟩ =>
        ⟨a * c, by simpa [inner_smul_right] using hc.const_mul a⟩ }
  have hW_closed : IsClosed (W : Set H) := by
    rw [← closure_subset_iff_isClosed]
    intro w hw
    suffices hcauchy : CauchySeq (fun k => ⟪x (φ k), w⟫_ℂ) from
      cauchySeq_tendsto_of_complete hcauchy
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (M + 1))
    have hdenom : 0 < 4 * (M + 1) := by linarith
    have hδ : 0 < δ := div_pos hε hdenom
    obtain ⟨w', hw'W, hdist⟩ := Metric.mem_closure_iff.mp hw δ hδ
    obtain ⟨c', hc'⟩ := hw'W
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc'.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk l hl => ?_⟩
    have hsplit : ⟪x (φ k), w⟫_ℂ - ⟪x (φ l), w⟫_ℂ =
        ⟪x (φ k) - x (φ l), w - w'⟫_ℂ + (⟪x (φ k), w'⟫_ℂ - ⟪x (φ l), w'⟫_ℂ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have h1 : ‖⟪x (φ k) - x (φ l), w - w'⟫_ℂ‖ ≤ ε / 2 := by
      have hww' : ‖w - w'‖ ≤ δ := by
        rw [← dist_eq_norm]
        exact hdist.le
      calc ‖⟪x (φ k) - x (φ l), w - w'⟫_ℂ‖
          ≤ ‖x (φ k) - x (φ l)‖ * ‖w - w'‖ := norm_inner_le_norm _ _
        _ ≤ (‖x (φ k)‖ + ‖x (φ l)‖) * ‖w - w'‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (M + M) * δ := by
            gcongr
            · exact hbdd (φ k)
            · exact hbdd (φ l)
        _ ≤ (2 * (M + 1)) * δ := by nlinarith
        _ = ε / 2 := by
            dsimp [δ]
            field_simp [hdenom.ne']
            ring
    have h2 : ‖⟪x (φ k), w'⟫_ℂ - ⟪x (φ l), w'⟫_ℂ‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hN k hk l hl
    rw [dist_eq_norm, hsplit]
    calc ‖⟪x (φ k) - x (φ l), w - w'⟫_ℂ + (⟪x (φ k), w'⟫_ℂ - ⟪x (φ l), w'⟫_ℂ)‖
        ≤ ‖⟪x (φ k) - x (φ l), w - w'⟫_ℂ‖ + ‖⟪x (φ k), w'⟫_ℂ - ⟪x (φ l), w'⟫_ℂ‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
      _ = ε := add_halves ε
  let S : Submodule ℂ H := (Submodule.span ℂ (Set.range x)).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hspan_le_W : Submodule.span ℂ (Set.range x) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact hφ_xm m
  have hS_le_W : S ≤ W :=
    closure_minimal hspan_le_W hW_closed
  have hS_orth_le_W : Sᗮ ≤ W := by
    intro z hz
    refine ⟨0, ?_⟩
    have hxS : ∀ k : ℕ, x (φ k) ∈ S := by
      intro k
      change x (φ k) ∈ (S : Set H)
      rw [Submodule.topologicalClosure_coe]
      exact subset_closure (Submodule.subset_span ⟨φ k, rfl⟩)
    have hz0 : ∀ k : ℕ, ⟪x (φ k), z⟫_ℂ = 0 :=
      fun k => (S.mem_orthogonal z).mp hz (x (φ k)) (hxS k)
    simp [hz0]
  have hW_all : ∀ w : H, w ∈ W := by
    intro w
    have hw_eq : w = (S.starProjection w : H) + (w - S.starProjection w) :=
      (add_sub_cancel _ _).symm
    rw [hw_eq]
    exact W.add_mem (hS_le_W (S.starProjection_apply_mem w))
      (hS_orth_le_W (S.sub_starProjection_mem_orthogonal w))
  let L_fn : H → ℂ := fun w => Classical.choose (hW_all w)
  have hL_fn : ∀ w : H, Filter.Tendsto (fun k => ⟪x (φ k), w⟫_ℂ) Filter.atTop (𝓝 (L_fn w)) :=
    fun w => Classical.choose_spec (hW_all w)
  let L_lin : H →ₗ[ℂ] ℂ :=
    { toFun := L_fn
      map_add' := fun w₁ w₂ =>
        tendsto_nhds_unique (hL_fn (w₁ + w₂))
          (by simpa [inner_add_right] using (hL_fn w₁).add (hL_fn w₂))
      map_smul' := fun a w =>
        tendsto_nhds_unique (hL_fn (a • w))
          (by simpa [inner_smul_right] using (hL_fn w).const_mul a) }
  have hL_bound : ∀ w : H, ‖L_lin w‖ ≤ M * ‖w‖ := by
    intro w
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (hL_fn w))
      (Filter.Eventually.of_forall fun k => ?_)
    calc ‖⟪x (φ k), w⟫_ℂ‖
        ≤ ‖x (φ k)‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hbdd (φ k)) (norm_nonneg w)
  let ℓ : StrongDual ℂ H := L_lin.mkContinuous M hL_bound
  let x_lim : H := (InnerProductSpace.toDual ℂ H).symm ℓ
  refine ⟨φ, x_lim, hφ_mono, fun w => ?_⟩
  have heq : ⟪x_lim, w⟫_ℂ = L_fn w := by
    calc ⟪x_lim, w⟫_ℂ
        = ℓ w := InnerProductSpace.toDual_symm_apply
      _ = L_fn w := rfl
  rw [heq]
  exact hL_fn w

theorem exists_diagonal_weak_subseq
    (H : ℕ → Type*) [∀ j, NormedAddCommGroup (H j)]
    [∀ j, InnerProductSpace ℂ (H j)] [∀ j, CompleteSpace (H j)]
    (x : ∀ j, ℕ → H j) (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hbdd : ∀ j ν, ‖x j ν‖ ≤ C j) :
    ∃ (φ : ℕ → ℕ) (x_lim : ∀ j, H j), StrictMono φ ∧
      ∀ (j : ℕ) (w : H j),
        Filter.Tendsto (fun m : ℕ => ⟪x j (φ m), w⟫_ℂ) Filter.atTop (𝓝 ⟪x_lim j, w⟫_ℂ) := by
  classical
  have h_ex : ∀ (j : ℕ) (ψ : {ψ : ℕ → ℕ // StrictMono ψ}),
      ∃ (σ : ℕ → ℕ) (lim : H j), StrictMono σ ∧
        ∀ w : H j, Filter.Tendsto (fun k : ℕ => ⟪x j (ψ.1 (σ k)), w⟫_ℂ)
          Filter.atTop (𝓝 ⟪lim, w⟫_ℂ) :=
    fun j ψ => exists_weak_subseq_of_bounded (fun k => x j (ψ.1 k)) (hC j)
      (fun k => hbdd j (ψ.1 k))
  let σ_step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → ℕ → ℕ :=
    fun j ψ => Classical.choose (h_ex j ψ)
  let lim_step : ∀ (j : ℕ), {ψ : ℕ → ℕ // StrictMono ψ} → H j :=
    fun j ψ => Classical.choose (Classical.choose_spec (h_ex j ψ))
  have hσ_spec : ∀ (j : ℕ) (ψ : {ψ : ℕ → ℕ // StrictMono ψ}),
      StrictMono (σ_step j ψ) ∧
        ∀ w : H j, Filter.Tendsto (fun k : ℕ => ⟪x j (ψ.1 (σ_step j ψ k)), w⟫_ℂ)
          Filter.atTop (𝓝 ⟪lim_step j ψ, w⟫_ℂ) :=
    fun j ψ => Classical.choose_spec (Classical.choose_spec (h_ex j ψ))
  let Φ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun j ψ => ⟨ψ.1 ∘ σ_step j ψ, ψ.2.comp (hσ_spec j ψ).1⟩
  have h_tail : ∀ {m k : ℕ}, m ≤ k → ∀ n : ℕ, ∃ r : ℕ, n ≤ r ∧ (Φ k).1 n = (Φ m).1 r := by
    intro m k hmk
    induction hmk with
    | refl => exact fun n => ⟨n, le_rfl, rfl⟩
    | @step k _ ih =>
        intro n
        obtain ⟨r, hr, heq⟩ := ih (σ_step k (Φ k) n)
        exact ⟨r, ((hσ_spec k (Φ k)).1.id_le n).trans hr, heq⟩
  let φ : ℕ → ℕ := fun m => (Φ m).1 m
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun m => ?_
    change (Φ m).1 m < (Φ m).1 (σ_step m (Φ m) (m + 1))
    exact (Φ m).2 (lt_of_lt_of_le (Nat.lt_succ_self m) ((hσ_spec m (Φ m)).1.id_le (m + 1)))
  let x_lim : ∀ j : ℕ, H j := fun j => lim_step j (Φ j)
  refine ⟨φ, x_lim, hφ_mono, fun j w => ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ((hσ_spec j (Φ j)).2 w) ε hε
  refine ⟨max N (j + 1), fun m hm => ?_⟩
  obtain ⟨r, hr, heq⟩ := h_tail (le_trans (le_max_right N (j + 1)) hm) m
  have hNr : N ≤ r := le_trans (le_max_left N (j + 1)) (le_trans hm hr)
  change dist ⟪x j ((Φ m).1 m), w⟫_ℂ ⟪lim_step j (Φ j), w⟫_ℂ < ε
  rw [heq]
  exact hN r hNr

/-! ### 2. Restriction, compatibility, and shell patching on compact exhaustions `K j` -/

theorem patch_weak_limits {n p q : ℕ} {Ω : Set (Cn n)}
    {K : ℕ → Set (Cn n)} (hK_comp : ∀ j, IsCompact (K j)) (hK_mono : Monotone K)
    (hK_union : (⋃ j, K j) = Ω)
    (hK_cov : ∀ L : Set (Cn n), IsCompact L → L ⊆ Ω → ∃ j : ℕ, L ⊆ K j)
    (u_seq : ℕ → PQForm n p q)
    (hu_seq : ∀ j ν, j < ν → AEStronglyMeasurable (u_seq ν) (volume.restrict (K j)) ∧
      IntegrableOn (fun z => ‖u_seq ν z‖ ^ 2) (K j) volume)
    (C : ℕ → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hbdd : ∀ j ν, j < ν → (∫ z in K j, ‖u_seq ν z‖ ^ 2) ≤ C j ^ 2) :
    ∃ (φ : ℕ → ℕ) (u : PQForm n p q) (hu_loc : MemEuclidL2LocForm Ω u), StrictMono φ ∧
      ∀ (j : ℕ) (w : PQL2On (K j) p q),
        Filter.Tendsto
          (fun m => if hjm : j < φ m then
            ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet (u_seq (φ m))
              (hu_seq j (φ m) hjm).2 (hu_seq j (φ m) hjm).1, w⟫_ℂ
            else 0)
          Filter.atTop
          (𝓝 ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet u
            (hu_loc.2 (K j) (hK_comp j) (hK_union ▸ Set.subset_iUnion K j))
            (hu_loc.1.mono_measure
              (Measure.restrict_mono (hK_union ▸ Set.subset_iUnion K j) le_rfl)), w⟫_ℂ) := by
  classical
  let H : ℕ → Type _ := fun j => PQL2On (K j) p q
  let x : ∀ j, ℕ → H j := fun j ν =>
    if h : j < ν then
      restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet (u_seq ν)
        (hu_seq j ν h).2 (hu_seq j ν h).1
    else 0
  have hx_bdd : ∀ j ν, ‖x j ν‖ ≤ C j := by
    intro j ν
    dsimp only [x]
    split_ifs with h
    · have hsq : ‖restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet (u_seq ν)
          (hu_seq j ν h).2 (hu_seq j ν h).1‖ ^ 2 ≤ C j ^ 2 := by
        rw [norm_sq_restrictPQL2On]
        exact hbdd j ν h
      nlinarith [norm_nonneg (restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet
        (u_seq ν) (hu_seq j ν h).2 (hu_seq j ν h).1), hC j]
    · simpa using hC j
  obtain ⟨φ, x_lim, hφ_mono, hwk⟩ := exists_diagonal_weak_subseq H x C hC hx_bdd
  have hcompat : ∀ (j N : ℕ) (hjN : j ≤ N),
      x_lim j = restrictPQL2Sub (hK_mono hjN) (x_lim N) := by
    intro j N hjN
    refine ext_inner_right ℂ fun w => ?_
    let w_ext : H N := extendZeroPQL2 (hK_mono hjN) (hK_comp j).isClosed.measurableSet w
    have hL : Filter.Tendsto (fun m => ⟪x j (φ m), w⟫_ℂ) Filter.atTop (𝓝 ⟪x_lim j, w⟫_ℂ) :=
      hwk j w
    have hR : Filter.Tendsto (fun m => ⟪x N (φ m), w_ext⟫_ℂ) Filter.atTop
        (𝓝 ⟪x_lim N, w_ext⟫_ℂ) :=
      hwk N w_ext
    have hev : (fun m => ⟪x j (φ m), w⟫_ℂ) =ᶠ[Filter.atTop]
        (fun m => ⟪x N (φ m), w_ext⟫_ℂ) := by
      filter_upwards [Filter.eventually_ge_atTop (N + 1)] with m hm
      have hNm : N < φ m := lt_of_lt_of_le (Nat.lt_succ_self N) (hm.trans (hφ_mono.id_le m))
      have hjm : j < φ m := lt_of_le_of_lt hjN hNm
      dsimp only [x]
      simp only [hjm, hNm, ↓reduceDIte]
      dsimp only [w_ext]
      rw [inner_extendZeroPQL2 (hK_mono hjN) (hK_comp j).isClosed.measurableSet,
        restrictPQL2Sub_restrictPQL2On (hK_mono hjN)
          (hK_comp j).isClosed.measurableSet (hK_comp N).isClosed.measurableSet]
    have heq := tendsto_nhds_unique hL (hR.congr' hev.symm)
    rwa [inner_extendZeroPQL2 (hK_mono hjN) (hK_comp j).isClosed.measurableSet] at heq
  have hcompat_ae : ∀ (j N : ℕ), j ≤ N → ∀ IJ : FormIdx n p q,
      (((x_lim j).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K j))) : Cn n → ℂ)
        =ᵐ[volume.restrict (K j)]
      (((x_lim N).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) := by
    intro j N hjN IJ
    have h1 := congrArg (fun v : H j => v.ofLp IJ) (hcompat j N hjN)
    have h2 : (((restrictPQL2Sub (hK_mono hjN) (x_lim N)).ofLp IJ :
        Lp (α := Cn n) ℂ 2 (volume.restrict (K j))) : Cn n → ℂ) =ᵐ[volume.restrict (K j)]
        (((x_lim N).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) :=
      MemLp.coeFn_toLp (memLp_restrict_mono (hK_mono hjN) ((x_lim N).ofLp IJ))
    filter_upwards [h2] with z hz
    rw [h1]
    exact hz
  let u : PQForm n p q := fun z =>
    if hz : z ∈ Ω then
      let j := Nat.find (Set.mem_iUnion.mp (hK_union.symm ▸ hz))
      FormFiber.ofCoeff fun I J =>
        (((x_lim j).ofLp (I, J) : Lp (α := Cn n) ℂ 2 (volume.restrict (K j))) : Cn n → ℂ) z
    else 0
  have hu_ae_KN : ∀ N : ℕ, u =ᵐ[volume.restrict (K N)]
      fun z => FormFiber.ofCoeff fun I J =>
        (((x_lim N).ofLp (I, J) : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) z := by
    intro N
    have h_all_j : ∀ j ∈ Finset.range (N + 1), ∀ᵐ z ∂volume,
        z ∈ K j → ∀ IJ : FormIdx n p q,
          (((x_lim j).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K j))) : Cn n → ℂ) z =
            (((x_lim N).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) z := by
      intro j hj
      have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hae_IJ : ∀ IJ : FormIdx n p q, ∀ᵐ z ∂volume, z ∈ K j →
          (((x_lim j).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K j))) : Cn n → ℂ) z =
            (((x_lim N).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) z := by
        intro IJ
        exact (ae_restrict_iff' (hK_comp j).isClosed.measurableSet).mp (hcompat_ae j N hjN IJ)
      filter_upwards [ae_all_iff.mpr hae_IJ] with z hz hzj IJ
      exact hz IJ hzj
    have hae_fin : ∀ᵐ z ∂volume, ∀ j ∈ Finset.range (N + 1), z ∈ K j → ∀ IJ : FormIdx n p q,
        (((x_lim j).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K j))) : Cn n → ℂ) z =
          (((x_lim N).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) z :=
      (Filter.eventually_all_finset (Finset.range (N + 1))).mpr h_all_j
    filter_upwards [ae_restrict_mem (hK_comp N).isClosed.measurableSet,
      ae_restrict_of_ae hae_fin] with z hzKN hz_eq
    have hzΩ : z ∈ Ω := hK_union ▸ Set.mem_iUnion.mpr ⟨N, hzKN⟩
    let j := Nat.find (Set.mem_iUnion.mp (hK_union.symm ▸ hzΩ))
    have hj_le : j ≤ N := Nat.find_min' _ hzKN
    have hj_mem : z ∈ K j := Nat.find_spec (Set.mem_iUnion.mp (hK_union.symm ▸ hzΩ))
    have h_eq : ∀ IJ : FormIdx n p q,
        (((x_lim j).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K j))) : Cn n → ℂ) z =
          (((x_lim N).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) z :=
      hz_eq j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)) hj_mem
    change (if hz : z ∈ Ω then _ else 0) = _
    simp only [hzΩ, ↓reduceDIte]
    exact FormFiber.ext fun I J => h_eq (I, J)
  have hu_KN_meas_int : ∀ N : ℕ,
      AEStronglyMeasurable u (volume.restrict (K N)) ∧
      IntegrableOn (fun z => ‖u z‖ ^ 2) (K N) volume := by
    intro N
    let uN : PQForm n p q := fun z => FormFiber.ofCoeff fun I J =>
      (((x_lim N).ofLp (I, J) : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) z
    have huN_meas : Measurable uN := by
      have hcoord : Measurable (fun z (IJ : FormIdx n p q) =>
          (((x_lim N).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) : Cn n → ℂ) z) :=
        Measurable.of_eval fun IJ =>
          (Lp.stronglyMeasurable ((x_lim N).ofLp IJ)).measurable
      exact (PiLp.continuous_toLp 2 (fun _ : FormIdx n p q => ℂ)).measurable.comp hcoord
    have hu_meas_N : AEStronglyMeasurable u (volume.restrict (K N)) :=
      huN_meas.aestronglyMeasurable.congr (hu_ae_KN N).symm
    have huN_int : IntegrableOn (fun z => ‖uN z‖ ^ 2) (K N) volume := by
      have hnorm : (fun z => ‖uN z‖ ^ 2) =
          fun z => ∑ IJ : FormIdx n p q,
            ‖(((x_lim N).ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict (K N))) :
              Cn n → ℂ) z‖ ^ 2 := by
        funext z
        rw [FormFiber.norm_sq_eq,
          ← Fintype.sum_prod_type' (fun I J => ‖FormFiber.coeff (uN z) I J‖ ^ 2)]
        rfl
      rw [hnorm]
      refine integrable_finsetSum Finset.univ fun IJ _ => ?_
      exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ((x_lim N).ofLp IJ))).mp
        (Lp.memLp _)
    have hu_int_N : IntegrableOn (fun z => ‖u z‖ ^ 2) (K N) volume := by
      refine huN_int.congr ?_
      filter_upwards [hu_ae_KN N] with z hz
      rw [hz]
    exact ⟨hu_meas_N, hu_int_N⟩
  have hu_loc : MemEuclidL2LocForm Ω u := by
    refine ⟨?_, ?_⟩
    · rw [← hK_union, aestronglyMeasurable_iUnion_iff]
      intro N
      exact (hu_KN_meas_int N).1
    · intro L hL_comp hL_sub
      obtain ⟨N, hLN⟩ := hK_cov L hL_comp hL_sub
      exact (hu_KN_meas_int N).2.mono_set hLN
  refine ⟨φ, u, hu_loc, hφ_mono, fun j w => ?_⟩
  have hlim_eq : restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet u
      (hu_loc.2 (K j) (hK_comp j) (hK_union ▸ Set.subset_iUnion K j))
      (hu_loc.1.mono_measure (Measure.restrict_mono (hK_union ▸ Set.subset_iUnion K j) le_rfl)) =
      x_lim j := by
    ext IJ : 1
    rw [MeasureTheory.Lp.ext_iff]
    have h1 := MemLp.coeFn_toLp (memLp_restrict_coeff_aux (K j) u
      (hu_loc.2 (K j) (hK_comp j) (hK_union ▸ Set.subset_iUnion K j))
      (hu_loc.1.mono_measure (Measure.restrict_mono (hK_union ▸ Set.subset_iUnion K j) le_rfl)) IJ)
    filter_upwards [h1, hu_ae_KN j] with z hz1 hz2
    change (((memLp_restrict_coeff_aux (K j) u
      (hu_loc.2 (K j) (hK_comp j) (hK_union ▸ Set.subset_iUnion K j))
      (hu_loc.1.mono_measure (Measure.restrict_mono (hK_union ▸ Set.subset_iUnion K j) le_rfl))
      IJ).toLp _ :
      Lp (α := Cn n) ℂ 2 (volume.restrict (K j))) : Cn n → ℂ) z = _
    rw [hz1, PQForm.coeff, hz2]
    rfl
  rw [hlim_eq]
  refine (hwk j w).congr fun m => ?_
  dsimp only [x]
  by_cases hjm : j < φ m
  · simp [hjm]
  · simp [hjm]

/-! ### 3. Distributional `∂̄` passage & DCT / weak lower semicontinuity weight passage -/

theorem isDistributionalDbar_of_weak_exhaustion {n p q : ℕ} {Ω : Set (Cn n)}
    {U : ℕ → Set (Cn n)} (hU_open : ∀ ν, IsOpen (U ν)) (hU_bdd : ∀ ν, Bornology.IsBounded (U ν))
    (hU_mono : Monotone U)
    (hU_sub : ∀ ν, closure (U ν) ⊆ U (ν + 1) ∧ closure (U ν) ⊆ Ω)
    (hU_union : (⋃ ν, U ν) = Ω)
    {u_seq : ℕ → PQForm n p q} {u : PQForm n p q} {f : PQForm n p (q + 1)}
    (hu_loc : MemEuclidL2LocForm Ω u)
    (hu_seq_loc : ∀ j ν, j < ν →
      AEStronglyMeasurable (u_seq ν) (volume.restrict (closure (U j))) ∧
      IntegrableOn (fun z => ‖u_seq ν z‖ ^ 2) (closure (U j)) volume)
    (hdbar : ∀ ν, IsDistributionalDbar (U ν) (u_seq ν) f)
    (hwk : ∀ (j : ℕ) (w : PQL2On (closure (U j)) p q),
      Filter.Tendsto
        (fun m => if hjm : j < m then
          ⟪restrictPQL2On (closure (U j)) isClosed_closure.measurableSet (u_seq m)
            (hu_seq_loc j m hjm).2 (hu_seq_loc j m hjm).1, w⟫_ℂ
          else 0)
        Filter.atTop
        (𝓝 ⟪restrictPQL2On (closure (U j)) isClosed_closure.measurableSet u
          (hu_loc.2 (closure (U j))
            (Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded (hU_bdd j))
            (hU_sub j).2)
          (hu_loc.1.mono_measure (Measure.restrict_mono (hU_sub j).2 le_rfl)), w⟫_ℂ)) :
    IsDistributionalDbar Ω u f := by
  classical
  intro I J ψ hψ
  obtain ⟨j, hj_sub⟩ := PseudoconvexExhaustion.exists_subset_exhaustion_of_isCompact
    hU_open hU_mono hU_union hψ.2.1 hψ.2.2
  let K : Set (Cn n) := closure (U j)
  have hK_comp : IsCompact K :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded (hU_bdd j)
  have hK_fin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  have hK_sub_Ω : K ⊆ Ω := (hU_sub j).2
  have hLHS_const : ∀ m : ℕ, j < m →
      (∫ z in U m, PQForm.coeff f I J z * ψ z) = ∫ z in Ω, PQForm.coeff f I J z * ψ z := by
    intro m hjm
    have hm_sub : U j ⊆ U m := hU_mono hjm.le
    have hUm_eq : (∫ z in U m, PQForm.coeff f I J z * ψ z) = ∫ z, PQForm.coeff f I J z * ψ z := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hm_sub (hj_sub h))
      simp [hψ0]
    have hΩ_eq : (∫ z in Ω, PQForm.coeff f I J z * ψ z) = ∫ z, PQForm.coeff f I J z * ψ z := by
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
      have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hψ.2.2 h)
      simp [hψ0]
    rw [hUm_eq, hΩ_eq]
  have h_coeff_tend : ∀ (J' : MultiIdx n q) (φ : Cn n → ℂ),
      Continuous φ → tsupport φ ⊆ U j →
      Filter.Tendsto
        (fun m => if hjm : j < m then
          ∫ z in U m, PQForm.coeff (u_seq m) I J' z * φ z
          else 0)
        Filter.atTop
        (𝓝 (∫ z in Ω, PQForm.coeff u I J' z * φ z)) := by
    intro J' φ hφ_cont hφ_sub
    obtain ⟨Mφ, hMφ⟩ := hK_comp.exists_bound_of_continuousOn hφ_cont.continuousOn
    have hstar_mem : MemLp (fun z => star (φ z)) 2 (volume.restrict K) := by
      refine MemLp.of_bound hφ_cont.star.aestronglyMeasurable Mφ ?_
      filter_upwards [ae_restrict_mem isClosed_closure.measurableSet] with z hz
      simpa using hMφ z hz
    let w : PQL2On K p q := WithLp.toLp 2 fun IJ =>
      if IJ = (I, J') then hstar_mem.toLp (fun z => star (φ z)) else 0
    have hinner_eq : ∀ (v : PQForm n p q)
        (hv_int : IntegrableOn (fun z => ‖v z‖ ^ 2) K volume)
        (hv_meas : AEStronglyMeasurable v (volume.restrict K)),
        ⟪w, restrictPQL2On K isClosed_closure.measurableSet v hv_int hv_meas⟫_ℂ =
          ∫ z in K, PQForm.coeff v I J' z * φ z := by
      intro v hv_int hv_meas
      rw [inner_conj_symm_restrictPQL2On]
      have hsum : (∑ IJ : FormIdx n p q,
          ∫ z in K, star (((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z) *
            PQForm.coeff v IJ.1 IJ.2 z) =
          ∫ z in K, star (((w.ofLp (I, J') :
              Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z) *
            PQForm.coeff v I J' z := by
        refine Finset.sum_eq_single (I, J') (fun IJ _ hne => ?_)
          (fun hnot => (hnot (Finset.mem_univ (I, J'))).elim)
        have hw0 : w.ofLp IJ = 0 := by simp [w, hne]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero (α := Cn n) ℂ 2 (volume.restrict K)] with z hz
        rw [hw0, hz]
        simp
      rw [hsum]
      have hwI : w.ofLp (I, J') = hstar_mem.toLp (fun z => star (φ z)) := by simp [w]
      rw [hwI]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp hstar_mem] with z hz
      rw [hz, star_star, mul_comm]
    have h_conj := (Complex.conjCLE.continuous.tendsto _).comp (hwk j w)
    have h_conj_eq : Filter.Tendsto
        (fun m => if hjm : j < m then
          ∫ z in K, PQForm.coeff (u_seq m) I J' z * φ z
          else 0)
        Filter.atTop
        (𝓝 (∫ z in K, PQForm.coeff u I J' z * φ z)) := by
      refine (h_conj.congr (fun m => ?_)).trans_eq ?_
      · dsimp only [Function.comp_apply, Complex.conjCLE_apply]
        by_cases hjm : j < m
        · simp only [hjm, ↓reduceDIte, inner_conj_symm]
          exact hinner_eq _ _ _
        · simp [hjm]
      · dsimp only [Complex.conjCLE_apply]
        rw [inner_conj_symm]
        exact congrArg 𝓝 (hinner_eq _ _ _)
    have h_int_Um : ∀ m : ℕ, j < m →
        (∫ z in U m, PQForm.coeff (u_seq m) I J' z * φ z) =
          ∫ z in K, PQForm.coeff (u_seq m) I J' z * φ z := by
      intro m hjm
      have hm_sub : U j ⊆ U m := hU_mono hjm.le
      have h1 : (∫ z in U m, PQForm.coeff (u_seq m) I J' z * φ z) =
          ∫ z, PQForm.coeff (u_seq m) I J' z * φ z := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hm_sub (hφ_sub h))
        simp [h0]
      have h2 : (∫ z in K, PQForm.coeff (u_seq m) I J' z * φ z) =
          ∫ z, PQForm.coeff (u_seq m) I J' z * φ z := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (subset_closure (hφ_sub h))
        simp [h0]
      rw [h1, h2]
    have h_int_Ω : (∫ z in Ω, PQForm.coeff u I J' z * φ z) =
        ∫ z in K, PQForm.coeff u I J' z * φ z := by
      have h1 : (∫ z in Ω, PQForm.coeff u I J' z * φ z) =
          ∫ z, PQForm.coeff u I J' z * φ z := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        have h0 : φ z = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => hz (hK_sub_Ω (subset_closure (hφ_sub h)))
        simp [h0]
      have h2 : (∫ z in K, PQForm.coeff u I J' z * φ z) =
          ∫ z, PQForm.coeff u I J' z * φ z := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
        have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (subset_closure (hφ_sub h))
        simp [h0]
      rw [h1, h2]
    rw [h_int_Ω]
    refine h_conj_eq.congr fun m => ?_
    by_cases hjm : j < m
    · simp only [hjm, ↓reduceDIte]
      exact (h_int_Um m hjm).symm
    · simp [hjm]
  have hRHS_tend : Filter.Tendsto
      (fun m => -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        (if hjm : j < m then
          ∫ z in U m, PQForm.coeff (u_seq m) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z
          else 0)))
      Filter.atTop
      (𝓝 (-(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z))) := by
    refine Filter.Tendsto.neg (Filter.Tendsto.const_mul _ (tendsto_finsetSum _ fun k _ => ?_))
    refine Filter.Tendsto.const_mul _ ?_
    have hdz_eq : dzbar k.1 ψ = CConvexGromov.dbarPartial k.1 ψ :=
      funext fun z => dzbar_eq_dbarPartial k.1 ψ z
    have hcont : Continuous (dzbar k.1 ψ) := by
      rw [hdz_eq]
      exact (CConvexGromov.contDiff_dbarPartial hψ.1 (m := 0) (by simp) k.1).continuous
    have htsupp : tsupport (dzbar k.1 ψ) ⊆ U j := by
      rw [hdz_eq]
      exact (CConvexGromov.tsupport_dbarPartial_subset k.1 ψ).trans hj_sub
    exact h_coeff_tend (MultiIdx.erase J k.1 k.2) (dzbar k.1 ψ) hcont htsupp
  have hev : (fun m => -(koszulSign p * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
      (if hjm : j < m then
        ∫ z in U m, PQForm.coeff (u_seq m) I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z
        else 0)))
      =ᶠ[Filter.atTop]
      (fun _ => ∫ z in Ω, PQForm.coeff f I J z * ψ z) := by
    filter_upwards [Filter.eventually_ge_atTop (j + 1)] with m hm
    have hjm : j < m := hm
    have hψ_Um : CConvexGromov.IsTestFn (U m) ψ :=
      ⟨hψ.1, hψ.2.1, hj_sub.trans (hU_mono hjm.le)⟩
    have hd := (hdbar m I J ψ hψ_Um).symm
    rw [hLHS_const m hjm] at hd
    simpa [hjm] using hd
  exact tendsto_nhds_unique tendsto_const_nhds (hRHS_tend.congr' hev)

private lemma memLp_scale_pql2_aux {n p q : ℕ} {K : Set (Cn n)} (hK : MeasurableSet K)
    {r : Cn n → ℝ} (hr_meas : AEStronglyMeasurable r (volume.restrict K))
    {B : ℝ} (hr_bdd : ∀ z ∈ K, |r z| ≤ B)
    (v : PQL2On K p q) (IJ : FormIdx n p q) :
    MemLp (fun z => (r z : ℂ) * ((v.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z)
      2 (volume.restrict K) := by
  have hm : AEStronglyMeasurable
      (fun z => (r z : ℂ) * ((v.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z)
      (volume.restrict K) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hr_meas).mul (Lp.aestronglyMeasurable _)
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  have hv_sq : Integrable (fun z =>
      ‖((v.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z‖ ^ 2)
      (volume.restrict K) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v.ofLp IJ))).mp (Lp.memLp _)
  refine (hv_sq.const_mul (B ^ 2)).mono' (hm.norm.pow 2) ?_
  filter_upwards [ae_restrict_mem hK] with z hz
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hr_bdd z hz) 2) (sq_nonneg _)

private noncomputable def scalePQL2On {n p q : ℕ} {K : Set (Cn n)} (hK : MeasurableSet K)
    {r : Cn n → ℝ} (hr_meas : AEStronglyMeasurable r (volume.restrict K))
    {B : ℝ} (hr_bdd : ∀ z ∈ K, |r z| ≤ B) (v : PQL2On K p q) : PQL2On K p q :=
  WithLp.toLp 2 fun IJ =>
    (memLp_scale_pql2_aux hK hr_meas hr_bdd v IJ).toLp
      (fun z => (r z : ℂ) * ((v.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z)

private lemma inner_scalePQL2On_left {n p q : ℕ} {K : Set (Cn n)} (hK : MeasurableSet K)
    {r : Cn n → ℝ} (hr_meas : AEStronglyMeasurable r (volume.restrict K))
    {B : ℝ} (hr_bdd : ∀ z ∈ K, |r z| ≤ B) (a b : PQL2On K p q) :
    ⟪scalePQL2On hK hr_meas hr_bdd a, b⟫_ℂ = ⟪a, scalePQL2On hK hr_meas hr_bdd b⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun IJ _ => ?_
  change ⟪(memLp_scale_pql2_aux hK hr_meas hr_bdd a IJ).toLp _, b.ofLp IJ⟫_ℂ =
    ⟪a.ofLp IJ, (memLp_scale_pql2_aux hK hr_meas hr_bdd b IJ).toLp _⟫_ℂ
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [MemLp.coeFn_toLp (memLp_scale_pql2_aux hK hr_meas hr_bdd a IJ),
    MemLp.coeFn_toLp (memLp_scale_pql2_aux hK hr_meas hr_bdd b IJ)] with z ha hb
  rw [ha, hb]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_mul']
  have hcr : star (r z : ℂ) = (r z : ℂ) := Complex.conj_ofReal (r z)
  rw [hcr]
  ring

private lemma norm_sq_scalePQL2On_restrict {n p q : ℕ} {K : Set (Cn n)} (hK : MeasurableSet K)
    {r : Cn n → ℝ} (hr_meas : AEStronglyMeasurable r (volume.restrict K))
    {B : ℝ} (hr_bdd : ∀ z ∈ K, |r z| ≤ B)
    (u : PQForm n p q) (hu : IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hm : AEStronglyMeasurable u (volume.restrict K)) :
    ‖scalePQL2On hK hr_meas hr_bdd (restrictPQL2On K hK u hu hm)‖ ^ 2 =
      ∫ z in K, ‖u z‖ ^ 2 * (r z) ^ 2 := by
  have hae : ∀ IJ : FormIdx n p q,
      (((scalePQL2On hK hr_meas hr_bdd (restrictPQL2On K hK u hu hm)).ofLp IJ :
        Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) =ᵐ[volume.restrict K]
        fun z => (r z : ℂ) * PQForm.coeff u IJ.1 IJ.2 z := by
    intro IJ
    have h1 := MemLp.coeFn_toLp (memLp_scale_pql2_aux hK hr_meas hr_bdd
      (restrictPQL2On K hK u hu hm) IJ)
    have h2 := MemLp.coeFn_toLp (memLp_restrict_coeff_aux K u hu hm IJ)
    filter_upwards [h1, h2] with z hz1 hz2
    change (((memLp_scale_pql2_aux hK hr_meas hr_bdd (restrictPQL2On K hK u hu hm) IJ).toLp _ :
      Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z = _
    rw [hz1]
    change (r z : ℂ) * (((memLp_restrict_coeff_aux K u hu hm IJ).toLp _ :
      Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z = _
    rw [hz2]
  have hterm : ∀ IJ : FormIdx n p q,
      ‖(scalePQL2On hK hr_meas hr_bdd (restrictPQL2On K hK u hu hm)).ofLp IJ‖ ^ 2 =
        ∫ z in K, ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 * (r z) ^ 2 := by
    intro IJ
    have hmem := memLp_scale_pql2_aux hK hr_meas hr_bdd (restrictPQL2On K hK u hu hm) IJ
    change ‖hmem.toLp _‖ ^ 2 = _
    rw [lp_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp hmem,
      MemLp.coeFn_toLp (memLp_restrict_coeff_aux K u hu hm IJ)] with z hz1 hz2
    rw [hz1]
    change ‖(r z : ℂ) * (((memLp_restrict_coeff_aux K u hu hm IJ).toLp _ :
      Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z‖ ^ 2 = _
    rw [hz2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
  have hint : ∀ IJ : FormIdx n p q,
      IntegrableOn (fun z => ‖PQForm.coeff u IJ.1 IJ.2 z‖ ^ 2 * (r z) ^ 2) K volume := by
    intro IJ
    have hmem := memLp_scale_pql2_aux hK hr_meas hr_bdd (restrictPQL2On K hK u hu hm) IJ
    have hi : Integrable (fun z => ‖((hmem.toLp _ :
        Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z‖ ^ 2) (volume.restrict K) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (hmem.toLp _))).mp
        (Lp.memLp (hmem.toLp _))
    refine hi.congr ?_
    filter_upwards [MemLp.coeFn_toLp hmem, MemLp.coeFn_toLp (memLp_restrict_coeff_aux K u hu hm IJ)]
      with z hz1 hz2
    rw [hz1]
    dsimp only [restrictPQL2On]
    rw [hz2, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_comm]
  rw [PiLp.norm_sq_eq_of_L2]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun IJ _ => hint IJ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  rw [← Finset.sum_mul]
  congr 1
  rw [FormFiber.norm_sq_eq,
    ← Fintype.sum_prod_type' (fun I J => ‖FormFiber.coeff (u z) I J‖ ^ 2)]
  rfl

theorem weighted_lintegral_le_of_dct_weak_limit {n p q : ℕ} {K : Set (Cn n)}
    (hK : IsCompact K) {u_seq : ℕ → PQForm n p q} {u : PQForm n p q}
    (hu_meas : AEStronglyMeasurable u (volume.restrict K))
    (hu_int : IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    (hu_seq_loc : ∀ m, AEStronglyMeasurable (u_seq m) (volume.restrict K) ∧
      IntegrableOn (fun z => ‖u_seq m z‖ ^ 2) K volume)
    {g_seq : ℕ → Cn n → ℝ} {g : Cn n → ℝ} {B I : ℝ}
    (hg_meas : ∀ m, AEStronglyMeasurable (g_seq m) (volume.restrict K))
    (hg_bdd : ∀ m, ∀ z ∈ K, 0 ≤ g_seq m z ∧ g_seq m z ≤ B)
    (hg_lim : ∀ z ∈ K, Filter.Tendsto (fun m => g_seq m z) Filter.atTop (𝓝 (g z)))
    (hwk : ∀ w : PQL2On K p q,
      Filter.Tendsto
        (fun m => ⟪restrictPQL2On K hK.isClosed.measurableSet (u_seq m)
          (hu_seq_loc m).2 (hu_seq_loc m).1, w⟫_ℂ)
        Filter.atTop
        (𝓝 ⟪restrictPQL2On K hK.isClosed.measurableSet u hu_int hu_meas, w⟫_ℂ))
    (hnorm : ∀ m, (∫ z in K, ‖u_seq m z‖ ^ 2 * (g_seq m z) ^ 2) ≤ I) :
    (∫⁻ z in K, ENNReal.ofReal (‖u z‖ ^ 2 * (g z) ^ 2)) ≤ ENNReal.ofReal I := by
  classical
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  let B₀ : ℝ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hg_seq_abs : ∀ m, ∀ z ∈ K, |g_seq m z| ≤ B₀ := fun m z hz => by
    have h := hg_bdd m z hz
    rw [abs_of_nonneg h.1]
    exact h.2.trans (le_max_left B 0)
  have hg_lim_ae : ∀ᵐ z ∂(volume.restrict K),
      Filter.Tendsto (fun m => g_seq m z) Filter.atTop (𝓝 (g z)) := by
    filter_upwards [ae_restrict_mem hK_meas] with z hz
    exact hg_lim z hz
  have hg_meas_lim : AEStronglyMeasurable g (volume.restrict K) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop hg_meas hg_lim_ae
  have hg_abs : ∀ z ∈ K, |g z| ≤ B₀ := fun z hz => by
    have h0 : 0 ≤ g z := ge_of_tendsto (hg_lim z hz)
      (Filter.Eventually.of_forall fun m => (hg_bdd m z hz).1)
    have hB : g z ≤ B₀ := le_of_tendsto (hg_lim z hz)
      (Filter.Eventually.of_forall fun m => (hg_bdd m z hz).2.trans (le_max_left B 0))
    rwa [abs_of_nonneg h0]
  let U_seq : ℕ → PQL2On K p q := fun m =>
    restrictPQL2On K hK_meas (u_seq m) (hu_seq_loc m).2 (hu_seq_loc m).1
  let U : PQL2On K p q := restrictPQL2On K hK_meas u hu_int hu_meas
  let T : ℕ → PQL2On K p q →L[ℂ] ℂ := fun m => innerSL ℂ (U_seq m)
  have hT_pt : ∀ v : PQL2On K p q, ∃ C_v : ℝ, ∀ m : ℕ, ‖T m v‖ ≤ C_v := by
    intro v
    have ht : Filter.Tendsto (fun m => ‖T m v‖) Filter.atTop (𝓝 ‖⟪U, v⟫_ℂ‖) :=
      (continuous_norm.tendsto _).comp (hwk v)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    let S₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      fun m => ‖T m v‖
    refine ⟨max S₀ (‖⟪U, v⟫_ℂ‖ + 1), fun m => ?_⟩
    by_cases hm : m ≤ N
    · exact le_trans (Finset.le_sup' (fun m => ‖T m v‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) (le_max_left _ _)
    · have hmN : N ≤ m := by omega
      have h1 := hN m hmN
      rw [Real.dist_eq] at h1
      have h2 : ‖T m v‖ ≤ ‖⟪U, v⟫_ℂ‖ + 1 := by linarith [le_abs_self (‖T m v‖ - ‖⟪U, v⟫_ℂ‖)]
      exact h2.trans (le_max_right _ _)
  obtain ⟨C_op, hC_op⟩ := banach_steinhaus hT_pt
  let C : ℝ := max C_op 0
  have hU_bdd : ∀ m : ℕ, ‖U_seq m‖ ≤ C := by
    intro m
    by_cases h0 : ‖U_seq m‖ = 0
    · rw [h0]; exact le_max_right C_op 0
    · have hpos : 0 < ‖U_seq m‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsq : ‖U_seq m‖ * ‖U_seq m‖ ≤ C * ‖U_seq m‖ := by
        calc ‖U_seq m‖ * ‖U_seq m‖
            = ‖U_seq m‖ ^ 2 := (sq _).symm
          _ = ‖⟪U_seq m, U_seq m⟫_ℂ‖ := by
              rw [inner_self_eq_norm_sq_to_K]
              norm_cast
              exact (abs_of_nonneg (sq_nonneg _)).symm
          _ = ‖T m (U_seq m)‖ := rfl
          _ ≤ ‖T m‖ * ‖U_seq m‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖U_seq m‖ :=
              mul_le_mul_of_nonneg_right ((hC_op m).trans (le_max_left _ _)) (norm_nonneg _)
      exact le_of_mul_le_mul_right hsq hpos
  let w : PQL2On K p q := scalePQL2On hK_meas hg_meas_lim hg_abs U
  let w_seq : ℕ → PQL2On K p q := fun m => scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) (U_seq m)
  have hI_nonneg : 0 ≤ I := by
    refine le_trans ?_ (hnorm 0)
    exact setIntegral_nonneg hK_meas fun z _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hw_seq_norm : ∀ m : ℕ, ‖w_seq m‖ ≤ Real.sqrt I := by
    intro m
    have hsq : ‖w_seq m‖ ^ 2 ≤ I := by
      dsimp only [w_seq, U_seq]
      rw [norm_sq_scalePQL2On_restrict]
      exact hnorm m
    have hsq' : ‖w_seq m‖ ^ 2 ≤ (Real.sqrt I) ^ 2 := by
      rwa [Real.sq_sqrt hI_nonneg]
    nlinarith [norm_nonneg (w_seq m), Real.sqrt_nonneg I]
  have hw_dct : Filter.Tendsto
      (fun m => ‖scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) w -
        scalePQL2On hK_meas hg_meas_lim hg_abs w‖)
      Filter.atTop (𝓝 0) := by
    have hcoord : ∀ IJ : FormIdx n p q, Filter.Tendsto
        (fun m => ∫ z in K,
          ‖((g_seq m z : ℂ) - (g z : ℂ)) *
            ((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      intro IJ
      let bound : Cn n → ℝ := fun z =>
        (2 * B₀) ^ 2 * ‖((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z‖ ^ 2
      have hbound_int : Integrable bound (volume.restrict K) :=
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (w.ofLp IJ))).mp
          (Lp.memLp _)).const_mul _
      have hF_meas : ∀ m : ℕ, AEStronglyMeasurable (fun z =>
          ‖((g_seq m z : ℂ) - (g z : ℂ)) *
            ((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z‖ ^ 2)
          (volume.restrict K) := by
        intro m
        have hm1 := (Complex.continuous_ofReal.comp_aestronglyMeasurable (hg_meas m)).sub
          (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_meas_lim)
        exact (hm1.mul (Lp.aestronglyMeasurable (w.ofLp IJ))).norm.pow 2
      have h_dom : ∀ m : ℕ, ∀ᵐ z ∂(volume.restrict K),
          ‖‖((g_seq m z : ℂ) - (g z : ℂ)) *
            ((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z‖ ^ 2‖ ≤
            bound z := by
        intro m
        filter_upwards [ae_restrict_mem hK_meas] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        have hsub_abs : |g_seq m z - g z| ≤ 2 * B₀ := by
          calc |g_seq m z - g z|
              ≤ |g_seq m z| + |g z| := abs_sub _ _
            _ ≤ B₀ + B₀ := add_le_add (hg_seq_abs m z hz) (hg_abs z hz)
            _ = 2 * B₀ := by ring
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hsub_abs 2) (sq_nonneg _)
      have h_lim : ∀ᵐ z ∂(volume.restrict K), Filter.Tendsto (fun m =>
          ‖((g_seq m z : ℂ) - (g z : ℂ)) *
            ((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z‖ ^ 2)
          Filter.atTop (𝓝 0) := by
        filter_upwards [hg_lim_ae] with z hz
        have hc : Filter.Tendsto (fun m => ((g_seq m z : ℂ) - (g z : ℂ)) *
            ((w.ofLp IJ : Lp (α := Cn n) ℂ 2 (volume.restrict K)) : Cn n → ℂ) z)
            Filter.atTop (𝓝 0) := by
          have h1 : Filter.Tendsto (fun m => (g_seq m z : ℂ) - (g z : ℂ)) Filter.atTop (𝓝 0) := by
            simpa using ((Complex.continuous_ofReal.tendsto (g z)).comp hz).sub_const (g z : ℂ)
          simpa using h1.mul_const _
        simpa using (hc.norm.pow 2)
      simpa using MeasureTheory.tendsto_integral_of_dominated_convergence
        bound hF_meas hbound_int h_dom h_lim
    have hsum : Filter.Tendsto (fun m =>
        ‖scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) w -
          scalePQL2On hK_meas hg_meas_lim hg_abs w‖ ^ 2)
        Filter.atTop (𝓝 0) := by
      have ht := tendsto_finsetSum (Finset.univ : Finset (FormIdx n p q)) fun IJ _ => hcoord IJ
      simp only [Finset.sum_const_zero] at ht
      refine ht.congr fun m => ?_
      symm
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun IJ _ => ?_
      have hdiff_lp : ((scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) w -
          scalePQL2On hK_meas hg_meas_lim hg_abs w).ofLp IJ :
          Lp (α := Cn n) ℂ 2 (volume.restrict K)) =
          (memLp_scale_pql2_aux hK_meas (hg_meas m) (hg_seq_abs m) w IJ).toLp _ -
          (memLp_scale_pql2_aux hK_meas hg_meas_lim hg_abs w IJ).toLp _ := rfl
      rw [hdiff_lp, lp_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      have hae1 := MemLp.coeFn_toLp (memLp_scale_pql2_aux hK_meas (hg_meas m) (hg_seq_abs m) w IJ)
      have hae2 := MemLp.coeFn_toLp (memLp_scale_pql2_aux hK_meas hg_meas_lim hg_abs w IJ)
      have hae_sub := Lp.coeFn_sub
        ((memLp_scale_pql2_aux hK_meas (hg_meas m) (hg_seq_abs m) w IJ).toLp _)
        ((memLp_scale_pql2_aux hK_meas hg_meas_lim hg_abs w IJ).toLp _)
      filter_upwards [hae1, hae2, hae_sub] with z hz1 hz2 hzs
      rw [hzs, Pi.sub_apply, hz1, hz2, ← sub_mul]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun m => Real.sqrt_sq (norm_nonneg _)
  have hw_inner_tend : Filter.Tendsto (fun m => ⟪w_seq m, w⟫_ℂ) Filter.atTop (𝓝 ⟪w, w⟫_ℂ) := by
    have h_split : ∀ m : ℕ, ⟪w_seq m, w⟫_ℂ - ⟪w, w⟫_ℂ =
        ⟪U_seq m, scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) w -
          scalePQL2On hK_meas hg_meas_lim hg_abs w⟫_ℂ +
        (⟪U_seq m, scalePQL2On hK_meas hg_meas_lim hg_abs w⟫_ℂ -
          ⟪U, scalePQL2On hK_meas hg_meas_lim hg_abs w⟫_ℂ) := by
      intro m
      dsimp only [w_seq, w]
      rw [inner_scalePQL2On_left, inner_scalePQL2On_left, inner_sub_right]
      ring
    have h1_tend : Filter.Tendsto (fun m =>
        ⟪U_seq m, scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) w -
          scalePQL2On hK_meas hg_meas_lim hg_abs w⟫_ℂ)
        Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => ?_)
        (by simpa using (tendsto_const_nhds (x := C)).mul hw_dct)
      calc ‖⟪U_seq m, scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) w -
            scalePQL2On hK_meas hg_meas_lim hg_abs w⟫_ℂ‖
          ≤ ‖U_seq m‖ * ‖scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) w -
            scalePQL2On hK_meas hg_meas_lim hg_abs w‖ := norm_inner_le_norm _ _
        _ ≤ C * ‖scalePQL2On hK_meas (hg_meas m) (hg_seq_abs m) w -
            scalePQL2On hK_meas hg_meas_lim hg_abs w‖ :=
            mul_le_mul_of_nonneg_right (hU_bdd m) (norm_nonneg _)
    have h2_tend : Filter.Tendsto (fun m =>
        ⟪U_seq m, scalePQL2On hK_meas hg_meas_lim hg_abs w⟫_ℂ -
          ⟪U, scalePQL2On hK_meas hg_meas_lim hg_abs w⟫_ℂ)
        Filter.atTop (𝓝 0) :=
      sub_self (⟪U, scalePQL2On hK_meas hg_meas_lim hg_abs w⟫_ℂ) ▸
        (hwk (scalePQL2On hK_meas hg_meas_lim hg_abs w)).sub_const _
    have hdiff_tend : Filter.Tendsto (fun m => ⟪w_seq m, w⟫_ℂ - ⟪w, w⟫_ℂ) Filter.atTop (𝓝 0) := by
      simpa only [h_split, add_zero] using h1_tend.add h2_tend
    have hadd := hdiff_tend.add_const ⟪w, w⟫_ℂ
    simpa using hadd
  have hw_sq_le : ‖w‖ ^ 2 ≤ I := by
    have hnorm_tend : Filter.Tendsto (fun m => ‖⟪w_seq m, w⟫_ℂ‖) Filter.atTop (𝓝 ‖⟪w, w⟫_ℂ‖) :=
      (continuous_norm.tendsto _).comp hw_inner_tend
    have hle_pt : ∀ m : ℕ, ‖⟪w_seq m, w⟫_ℂ‖ ≤ Real.sqrt I * ‖w‖ := fun m =>
      (norm_inner_le_norm (w_seq m) w).trans
        (mul_le_mul_of_nonneg_right (hw_seq_norm m) (norm_nonneg w))
    have hlim_le : ‖⟪w, w⟫_ℂ‖ ≤ Real.sqrt I * ‖w‖ :=
      le_of_tendsto hnorm_tend (Filter.Eventually.of_forall hle_pt)
    have hself : ‖⟪w, w⟫_ℂ‖ = ‖w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
      exact Real.norm_of_nonneg (sq_nonneg _)
    rw [hself] at hlim_le
    by_cases hw0 : ‖w‖ = 0
    · simpa [hw0] using hI_nonneg
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hw_le : ‖w‖ ≤ Real.sqrt I := by
        refine le_of_mul_le_mul_right ?_ hw_pos
        simpa [sq] using hlim_le
      calc ‖w‖ ^ 2
          ≤ (Real.sqrt I) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
        _ = I := Real.sq_sqrt hI_nonneg
  have hint_w : IntegrableOn (fun z => ‖u z‖ ^ 2 * (g z) ^ 2) K volume := by
    refine (hu_int.const_mul (B₀ ^ 2)).mono'
      ((hu_meas.norm.pow 2).mul (hg_meas_lim.pow 2)) ?_
    filter_upwards [ae_restrict_mem hK_meas] with z hz
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm (B₀ ^ 2)]
    have hg_sq : (g z) ^ 2 ≤ B₀ ^ 2 := by
      have := hg_abs z hz
      rw [← sq_abs (g z)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
    exact mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)
  have hw_eq_int : ‖w‖ ^ 2 = ∫ z in K, ‖u z‖ ^ 2 * (g z) ^ 2 := by
    dsimp only [w, U]
    exact norm_sq_scalePQL2On_restrict hK_meas hg_meas_lim hg_abs u hu_int hu_meas
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_w
    (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← hw_eq_int]
  exact ENNReal.ofReal_le_ofReal hw_sq_le

/-! ### 4. Proper `EReal` solver & full `w9Hormander` theorem (`pf-p10-hormander-limitSolve`) -/

private lemma isDistributionalDbar_mono {n p q : ℕ} {U V : Set (Cn n)} (hUV : U ⊆ V)
    {u : PQForm n p q} {g : PQForm n p (q + 1)} (hd : IsDistributionalDbar V u g) :
    IsDistributionalDbar U u g := by
  intro I J ψ hψ
  have hψV : CConvexGromov.IsTestFn V ψ := ⟨hψ.1, hψ.2.1, hψ.2.2.trans hUV⟩
  have hdV := hd I J ψ hψV
  have hLHS : (∫ z in U, PQForm.coeff g I J z * ψ z) =
      ∫ z in V, PQForm.coeff g I J z * ψ z := by
    have h1 : (∫ z in U, PQForm.coeff g I J z * ψ z) = ∫ z, PQForm.coeff g I J z * ψ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hψ.2.2 h)
        simp [h0]
    have h2 : (∫ z in V, PQForm.coeff g I J z * ψ z) = ∫ z, PQForm.coeff g I J z * ψ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have h0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hUV (hψ.2.2 h))
        simp [h0]
    rw [h1, h2]
  have hRHS : ∀ k : {i // i ∈ J.1},
      (∫ z in U, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        ∫ z in V, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
    intro k
    have hts := (hψ.dbarPartial k.1).2.2
    have hdz : dzbar k.1 ψ = CConvexGromov.dbarPartial k.1 ψ :=
      funext fun z => dzbar_eq_dbarPartial k.1 ψ z
    have h1 : (∫ z in U, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        ∫ z, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have h0 : dzbar k.1 ψ z = 0 := by
          rw [hdz]
          exact image_eq_zero_of_notMem_tsupport fun h => hz (hts h)
        simp [h0]
    have h2 : (∫ z in V, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
        ∫ z, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        have h0 : dzbar k.1 ψ z = 0 := by
          rw [hdz]
          exact image_eq_zero_of_notMem_tsupport fun h => hz (hUV (hts h))
        simp [h0]
    rw [h1, h2]
  rw [hLHS]
  simp_rw [hRHS]
  exact hdV

private lemma le_truncEReal_of_lt_top_aux {k : ℝ} {x : EReal} (hx : x < ⊤) :
    x ≤ (PshRegularization.truncEReal k x : EReal) := by
  induction x with
  | bot => exact bot_le
  | top => exact absurd hx (lt_irrefl _)
  | coe r =>
      change (r : EReal) ≤ ((max r (-k) : ℝ) : EReal)
      exact EReal.coe_le_coe_iff.mpr (le_max_left _ _)

private lemma neg_le_truncEReal_of_lt_top_aux {k : ℝ} {x : EReal} (hx : x < ⊤) :
    -k ≤ PshRegularization.truncEReal k x := by
  induction x with
  | bot => change -k ≤ -k; exact le_rfl
  | top => exact absurd hx (lt_irrefl _)
  | coe r => change -k ≤ max r (-k); exact le_max_right _ _

private lemma measurable_indicator_truncEReal {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ) (k : ℕ) :
    Measurable (Ω.indicator (fun z => PshRegularization.truncEReal k (φ z))) := by
  let u : Cn n → ℝ := fun z => PshRegularization.truncEReal k (φ z)
  have husc : UpperSemicontinuousOn (fun z => (u z : EReal)) Ω :=
    (PshRegularization.isERealPshOn_truncEReal hφ k).1
  have hopen_set : ∀ b : ℝ, IsOpen {z : Cn n | z ∈ Ω ∧ u z < b} := by
    intro b
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxΩ, hxb⟩
    have hlt : (u x : EReal) < (b : EReal) := EReal.coe_lt_coe_iff.mpr hxb
    have hev : ∀ᶠ z in 𝓝[Ω] x, (u z : EReal) < (b : EReal) := husc x hxΩ (b : EReal) hlt
    rw [hΩ.nhdsWithin_eq hxΩ] at hev
    filter_upwards [hev, hΩ.mem_nhds hxΩ] with z hzb hzΩ
    exact ⟨hzΩ, EReal.coe_lt_coe_iff.mp hzb⟩
  refine measurable_of_Iio fun b => ?_
  by_cases hb : 0 < b
  · have hpre : (Ω.indicator u) ⁻¹' Set.Iio b = Ωᶜ ∪ {z : Cn n | z ∈ Ω ∧ u z < b} := by
      ext z
      by_cases hz : z ∈ Ω <;> simp [hz, hb, u]
    rw [hpre]
    exact hΩ.measurableSet.compl.union (hopen_set b).measurableSet
  · have hpre : (Ω.indicator u) ⁻¹' Set.Iio b = {z : Cn n | z ∈ Ω ∧ u z < b} := by
      ext z
      by_cases hz : z ∈ Ω <;> simp [hz, hb, u]
    rw [hpre]
    exact (hopen_set b).measurableSet

private lemma aestronglyMeasurable_truncEReal {n : ℕ} {Ω K : Set (Cn n)} (hΩ : IsOpen Ω)
    (hK : MeasurableSet K) (hK_sub : K ⊆ Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ) (k : ℕ) :
    AEStronglyMeasurable (fun z => PshRegularization.truncEReal k (φ z)) (volume.restrict K) := by
  refine (measurable_indicator_truncEReal hΩ hφ k).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem hK] with z hz
  exact Set.indicator_of_mem (hK_sub hz) _

private lemma weight_factor_sq {n : ℕ} (z : Cn n) (y : ℝ) :
    ((1 + ‖z‖ ^ 2) ^ (-1 : ℝ) * Real.exp (-y / 2)) ^ 2 =
      (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-y) := by
  have hpos : (0 : ℝ) < 1 + ‖z‖ ^ 2 := by positivity
  rw [mul_pow]
  congr 1
  · rw [Real.rpow_neg hpos.le, Real.rpow_one, Real.rpow_neg hpos.le, Real.rpow_two, inv_pow]
  · rw [sq, ← Real.exp_add]
    ring_nf

private lemma ennreal_weight_factor {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (z : Cn n) (y : ℝ) :
    ENNReal.ofReal (a * ((1 + ‖z‖ ^ 2) ^ (-1 : ℝ) * Real.exp (-y / 2)) ^ 2) =
      ENNReal.ofReal (a * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-(y : EReal)) := by
  rw [weight_factor_sq, ← mul_assoc,
    ENNReal.ofReal_mul (mul_nonneg ha (Real.rpow_nonneg (by positivity) _)),
    ← EReal.coe_neg, EReal.exp_coe]

private lemma aestronglyMeasurable_weight_sqrt {n : ℕ} {K : Set (Cn n)}
    {y : Cn n → ℝ} (hy : AEStronglyMeasurable y (volume.restrict K)) :
    AEStronglyMeasurable (fun z => (1 + ‖z‖ ^ 2) ^ (-1 : ℝ) * Real.exp (-y z / 2))
      (volume.restrict K) := by
  have h1 : Continuous (fun z : Cn n => (1 + ‖z‖ ^ 2) ^ (-1 : ℝ)) :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
  have h2 : Continuous (fun t : ℝ => Real.exp (-t / 2)) :=
    Real.continuous_exp.comp (continuous_neg.div_const 2)
  exact h1.aestronglyMeasurable.mul (h2.comp_aestronglyMeasurable hy)

private lemma integrableOn_sq_mul_bounded {n p q : ℕ} {K : Set (Cn n)} (hK : MeasurableSet K)
    {u : PQForm n p q} (hu_int : IntegrableOn (fun z => ‖u z‖ ^ 2) K volume)
    {g : Cn n → ℝ} (hg_meas : AEStronglyMeasurable g (volume.restrict K))
    {B : ℝ} (hg_bdd : ∀ z ∈ K, 0 ≤ g z ∧ g z ≤ B) :
    IntegrableOn (fun z => ‖u z‖ ^ 2 * (g z) ^ 2) K volume := by
  let B₀ : ℝ := max B 0
  refine (hu_int.const_mul (B₀ ^ 2)).mono'
    (hu_int.aestronglyMeasurable.mul (hg_meas.pow 2)) ?_
  filter_upwards [ae_restrict_mem hK] with z hz
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), mul_comm (B₀ ^ 2)]
  have hg_le : g z ≤ B₀ := (hg_bdd z hz).2.trans (le_max_left B 0)
  have hg_sq : (g z) ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (hg_bdd z hz).1 hg_le 2
  exact mul_le_mul_of_nonneg_left hg_sq (sq_nonneg _)

/-- Hörmander's weighted `L²` existence theorem for proper `EReal`-valued plurisubharmonic weights
(`Standard.Psh.IsProperERealPshOn Ω φ`) on an arbitrary pseudoconvex open set `Ω ⊆ ℂⁿ`. -/
theorem hormander_ereal_proper {n p q : ℕ} {Ω : Set (Cn n)}
    (hΩ : CConvexGromov.IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsProperERealPshOn Ω φ)
    (hp : p ≤ n) (hq : q < n) {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form Ω φ f) (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
  classical
  let _ := hp
  let _ := hq
  have hΩ_open : IsOpen Ω := hΩ.1
  have hφ_er : Standard.Psh.IsERealPshOn Ω φ := hφ.isERealPshOn
  let I_f_enn : ℝ≥0∞ := ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z)
  have hIf_ne_top : I_f_enn ≠ ⊤ := hf_l2.2.ne
  let I_f : ℝ := I_f_enn.toReal
  have hIf_eq : ENNReal.ofReal I_f = I_f_enn := ENNReal.ofReal_toReal hIf_ne_top
  have hIf_nonneg : 0 ≤ I_f := ENNReal.toReal_nonneg
  obtain ⟨U, hU_bdd, hU_sub, hU_pc, hU_union⟩ :=
    PseudoconvexExhaustion.exists_smooth_pseudoconvex_exhaustion hΩ
  have hU_open : ∀ ν, IsOpen (U ν) := fun ν => (hU_pc ν).1.1
  have hU_mono : Monotone U :=
    monotone_nat_of_le_succ fun ν => subset_closure.trans (hU_sub ν).1
  have hU_sub_Ω : ∀ ν, U ν ⊆ Ω := fun ν => subset_closure.trans (hU_sub ν).2
  let K : ℕ → Set (Cn n) := fun j => closure (U j)
  have hK_comp : ∀ j, IsCompact (K j) := fun j =>
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded (hU_bdd j)
  have hK_mono : Monotone K := fun _ _ h => closure_mono (hU_mono h)
  have hK_sub_Ω : ∀ j, K j ⊆ Ω := fun j => (hU_sub j).2
  have hK_union : (⋃ j, K j) = Ω := by
    ext z
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩; exact hK_sub_Ω j hj
    · intro hz
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hU_union.symm ▸ hz)
      exact ⟨j, subset_closure hj⟩
  have hK_cov : ∀ L : Set (Cn n), IsCompact L → L ⊆ Ω → ∃ j : ℕ, L ⊆ K j := by
    intro L hL_comp hL_sub
    obtain ⟨j, hj⟩ := PseudoconvexExhaustion.exists_subset_exhaustion_of_isCompact
      hU_open hU_mono hU_union hL_comp hL_sub
    exact ⟨j, hj.trans subset_closure⟩
  have hK_sub_U : ∀ {j ν : ℕ}, j < ν → K j ⊆ U ν := fun {j ν} hjν =>
    (hU_sub j).1.trans (hU_mono hjν)
  obtain ⟨ψ, M, hψ_cd, hψ_psh, hψ_ge, hψ_bdd, hψ_lim⟩ :=
    PshRegularization.exists_smooth_psh_approx hΩ_open hφ_er hU_open hU_bdd hU_sub
  have hsolve : ∀ (k ν : ℕ), ∃ u : PQForm n p q,
      MemEuclidL2LocForm (U ν) u ∧
      IntegrableOn (fun z => ‖u z‖ ^ 2) (U ν) volume ∧
      IsDistributionalDbar (U ν) u f ∧
      (∫⁻ z in U ν, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
          EReal.exp (-(ψ k ν z : EReal))) ≤ I_f_enn := by
    intro k ν
    have hf_l2_ν : MemWeightedL2Form (U ν) (fun z => (ψ k ν z : EReal)) f := by
      refine ⟨hf_l2.1.mono_measure (Measure.restrict_mono (hU_sub_Ω ν) le_rfl), ?_⟩
      have hle_wt : (∫⁻ z in U ν, ENNReal.ofReal (‖f z‖ ^ 2) *
          EReal.exp (-(ψ k ν z : EReal))) ≤
          ∫⁻ z in U ν, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (hU_open ν).measurableSet] with z hz
        have h1 : φ z ≤ (PshRegularization.truncEReal k (φ z) : EReal) :=
          le_truncEReal_of_lt_top_aux (hφ_er.2.1 z (hU_sub_Ω ν hz))
        have h2 : (PshRegularization.truncEReal k (φ z) : EReal) ≤ (ψ k ν z : EReal) :=
          EReal.coe_le_coe_iff.mpr (hψ_ge k ν z hz)
        have h3 : EReal.exp (-(ψ k ν z : EReal)) ≤ EReal.exp (-φ z) :=
          EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr (h1.trans h2))
        exact mul_le_mul_of_nonneg_left h3 zero_le
      exact (hle_wt.trans (lintegral_mono' (Measure.restrict_mono (hU_sub_Ω ν) le_rfl) le_rfl)).trans_lt
        hf_l2.2
    have hf_dbar_ν : IsDistributionalDbar (U ν) f 0 :=
      isDistributionalDbar_mono (hU_sub_Ω ν) hf_dbar
    obtain ⟨u, hu_loc, hu_int, hu_dbar, h_en⟩ :=
      SmoothPshSolve.hormander_smooth_bounded (hU_bdd ν) (hU_pc ν).1 (hU_pc ν).2
        ((hψ_cd k ν).of_le (by norm_num)) (hψ_psh k ν) hf_l2_ν hf_dbar_ν
    have h_rhs_le : (∫⁻ z in U ν, ENNReal.ofReal (‖f z‖ ^ 2) *
        EReal.exp (-(ψ k ν z : EReal))) ≤ I_f_enn := by
      have hle_wt : (∫⁻ z in U ν, ENNReal.ofReal (‖f z‖ ^ 2) *
          EReal.exp (-(ψ k ν z : EReal))) ≤
          ∫⁻ z in U ν, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (hU_open ν).measurableSet] with z hz
        have h1 : φ z ≤ (PshRegularization.truncEReal k (φ z) : EReal) :=
          le_truncEReal_of_lt_top_aux (hφ_er.2.1 z (hU_sub_Ω ν hz))
        have h2 : (PshRegularization.truncEReal k (φ z) : EReal) ≤ (ψ k ν z : EReal) :=
          EReal.coe_le_coe_iff.mpr (hψ_ge k ν z hz)
        have h3 : EReal.exp (-(ψ k ν z : EReal)) ≤ EReal.exp (-φ z) :=
          EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr (h1.trans h2))
        exact mul_le_mul_of_nonneg_left h3 zero_le
      exact hle_wt.trans (lintegral_mono' (Measure.restrict_mono (hU_sub_Ω ν) le_rfl) le_rfl)
    exact ⟨u, hu_loc, hu_int, hu_dbar, h_en.trans h_rhs_le⟩
  let u_raw : ℕ → ℕ → PQForm n p q := fun k ν => Classical.choose (hsolve k ν)
  have hu_raw_loc : ∀ k ν, MemEuclidL2LocForm (U ν) (u_raw k ν) :=
    fun k ν => (Classical.choose_spec (hsolve k ν)).1
  have hu_raw_int : ∀ k ν, IntegrableOn (fun z => ‖u_raw k ν z‖ ^ 2) (U ν) volume :=
    fun k ν => (Classical.choose_spec (hsolve k ν)).2.1
  have hu_raw_dbar : ∀ k ν, IsDistributionalDbar (U ν) (u_raw k ν) f :=
    fun k ν => (Classical.choose_spec (hsolve k ν)).2.2.1
  have hu_raw_energy : ∀ k ν,
      (∫⁻ z in U ν, ENNReal.ofReal (‖u_raw k ν z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
          EReal.exp (-(ψ k ν z : EReal))) ≤ I_f_enn :=
    fun k ν => (Classical.choose_spec (hsolve k ν)).2.2.2
  have hR_ex : ∀ j : ℕ, ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ K j, ‖z‖ ≤ R := by
    intro j
    obtain ⟨R₀, hR₀⟩ := (hK_comp j).exists_bound_of_continuousOn continuous_norm.continuousOn
    refine ⟨max R₀ 0, le_max_right _ _, fun z hz => ?_⟩
    have h1 := hR₀ z hz
    rw [Real.norm_of_nonneg (norm_nonneg z)] at h1
    exact h1.trans (le_max_left _ _)
  let R : ℕ → ℝ := fun j => Classical.choose (hR_ex j)
  have hR_nonneg : ∀ j, 0 ≤ R j := fun j => (Classical.choose_spec (hR_ex j)).1
  have hR_bound : ∀ j, ∀ z ∈ K j, ‖z‖ ≤ R j := fun j => (Classical.choose_spec (hR_ex j)).2
  let c : ℕ → ℝ := fun j => (1 + R j ^ 2) ^ (-2 : ℝ) * Real.exp (-M j)
  have hc_pos : ∀ j, 0 < c j := fun j => mul_pos (by positivity) (Real.exp_pos _)
  let C : ℕ → ℝ := fun j => Real.sqrt (I_f / c j)
  have hC_nonneg : ∀ j, 0 ≤ C j := fun j => Real.sqrt_nonneg _
  have hL2_of_energy : ∀ (j : ℕ) (v : PQForm n p q) (y : Cn n → ℝ),
      IntegrableOn (fun z => ‖v z‖ ^ 2) (K j) volume →
      (∀ z ∈ K j, y z ≤ M j) →
      (∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
          EReal.exp (-(y z : EReal))) ≤ I_f_enn →
      (∫ z in K j, ‖v z‖ ^ 2) ≤ C j ^ 2 := by
    intro j v y hv_int hy_le h_en
    have hc_le : ENNReal.ofReal (c j) * (∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2)) ≤ I_f_enn := by
      have h1 : ENNReal.ofReal (c j) * (∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2)) ≤
          ∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
            EReal.exp (-(y z : EReal)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem (hK_comp j).isClosed.measurableSet] with z hz
        have h1z_pos : 0 < 1 + ‖z‖ ^ 2 := by positivity
        have h1R_pos : 0 < 1 + R j ^ 2 := by positivity
        have hnz : 1 + ‖z‖ ^ 2 ≤ 1 + R j ^ 2 := by
          nlinarith [norm_nonneg z, hR_bound j z hz]
        have hrpow : (1 + R j ^ 2) ^ (-2 : ℝ) ≤ (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) := by
          rw [Real.rpow_neg h1R_pos.le, Real.rpow_neg h1z_pos.le, Real.rpow_two, Real.rpow_two]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ h1z_pos.le hnz 2)
        have hexp : Real.exp (-M j) ≤ Real.exp (-y z) :=
          Real.exp_le_exp.mpr (neg_le_neg (hy_le z hz))
        have hprod : c j ≤ (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-y z) :=
          mul_le_mul hrpow hexp (Real.exp_pos _).le (by positivity)
        rw [← EReal.coe_neg, EReal.exp_coe,
          ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg h1z_pos.le _)),
          ← ENNReal.ofReal_mul (hc_pos j).le]
        refine ENNReal.ofReal_le_ofReal ?_
        calc c j * ‖v z‖ ^ 2
            = ‖v z‖ ^ 2 * c j := mul_comm _ _
          _ ≤ ‖v z‖ ^ 2 * ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-y z)) :=
              mul_le_mul_of_nonneg_left hprod (sq_nonneg _)
          _ = ‖v z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-y z) := by ring
      exact h1.trans h_en
    have hv_ofReal : (∫⁻ z in K j, ENNReal.ofReal (‖v z‖ ^ 2)) =
        ENNReal.ofReal (∫ z in K j, ‖v z‖ ^ 2) :=
      (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hv_int
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
    rw [hv_ofReal, ← ENNReal.ofReal_mul (hc_pos j).le, ← hIf_eq] at hc_le
    have hc_real : c j * ∫ z in K j, ‖v z‖ ^ 2 ≤ I_f := by
      have hv_nn : 0 ≤ ∫ z in K j, ‖v z‖ ^ 2 :=
        setIntegral_nonneg (hK_comp j).isClosed.measurableSet fun _ _ => sq_nonneg _
      exact (ENNReal.ofReal_le_ofReal_iff hIf_nonneg).mp hc_le
    have hdiv : (∫ z in K j, ‖v z‖ ^ 2) ≤ I_f / c j :=
      (le_div_iff₀ (hc_pos j)).mpr (by linarith)
    have hsq : C j ^ 2 = I_f / c j :=
      Real.sq_sqrt (div_nonneg hIf_nonneg (hc_pos j).le)
    linarith
  have hstep_k : ∀ k : ℕ, ∃ u_k : PQForm n p q,
      MemEuclidL2LocForm Ω u_k ∧
      IsDistributionalDbar Ω u_k f ∧
      ∀ j : ℕ, (∫⁻ z in K j, ENNReal.ofReal (‖u_k z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
          EReal.exp (-(PshRegularization.truncEReal k (φ z) : EReal))) ≤ I_f_enn := by
    intro k
    have hu_seq_loc : ∀ j ν, j < ν →
        AEStronglyMeasurable (u_raw k ν) (volume.restrict (K j)) ∧
        IntegrableOn (fun z => ‖u_raw k ν z‖ ^ 2) (K j) volume := fun j ν hjν =>
      ⟨(hu_raw_loc k ν).1.mono_measure (Measure.restrict_mono (hK_sub_U hjν) le_rfl),
        (hu_raw_int k ν).mono_set (hK_sub_U hjν)⟩
    have hbdd_k : ∀ j ν, j < ν → (∫ z in K j, ‖u_raw k ν z‖ ^ 2) ≤ C j ^ 2 := by
      intro j ν hjν
      refine hL2_of_energy j (u_raw k ν) (ψ k ν) (hu_seq_loc j ν hjν).2
        (fun z hz => (hψ_bdd j k ν hjν.le z hz).2) ?_
      exact (lintegral_mono' (Measure.restrict_mono (hK_sub_U hjν) le_rfl) le_rfl).trans
        (hu_raw_energy k ν)
    obtain ⟨φ_k, u_k, hu_k_loc, hφ_k_mono, hwk_k⟩ :=
      patch_weak_limits hK_comp hK_mono hK_union hK_cov (u_raw k) hu_seq_loc C hC_nonneg hbdd_k
    have hu_k_dbar : IsDistributionalDbar Ω u_k f := by
      refine isDistributionalDbar_of_weak_exhaustion hU_open hU_bdd hU_mono hU_sub hU_union
        (u_seq := fun m => u_raw k (φ_k m)) hu_k_loc ?_ ?_ ?_
      · intro j m hjm
        exact hu_seq_loc j (φ_k m) (lt_of_lt_of_le hjm (hφ_k_mono.id_le m))
      · intro m
        exact isDistributionalDbar_mono (hU_mono (hφ_k_mono.id_le m)) (hu_raw_dbar k (φ_k m))
      · intro j w
        refine (hwk_k j w).congr' ?_
        filter_upwards [Filter.eventually_ge_atTop (j + 1)] with m hm
        have hjm : j < m := hm
        have hjφ : j < φ_k m := lt_of_lt_of_le hjm (hφ_k_mono.id_le m)
        simp only [hjm, hjφ, ↓reduceDIte]
        rfl
    refine ⟨u_k, hu_k_loc, hu_k_dbar, fun j => ?_⟩
    let shift : ℕ → ℕ := fun m => φ_k (m + (j + 1))
    have hshift_gt : ∀ m : ℕ, j < shift m := fun m =>
      lt_of_lt_of_le (Nat.lt_succ_self j)
        ((Nat.le_add_left (j + 1) m).trans (hφ_k_mono.id_le (m + (j + 1))))
    let g_seq : ℕ → Cn n → ℝ := fun m z =>
      (1 + ‖z‖ ^ 2) ^ (-1 : ℝ) * Real.exp (-ψ k (shift m) z / 2)
    let g : Cn n → ℝ := fun z =>
      (1 + ‖z‖ ^ 2) ^ (-1 : ℝ) * Real.exp (-PshRegularization.truncEReal k (φ z) / 2)
    have hg_meas : ∀ m : ℕ, AEStronglyMeasurable (g_seq m) (volume.restrict (K j)) := fun m =>
      aestronglyMeasurable_weight_sqrt (hψ_cd k (shift m)).continuous.aestronglyMeasurable
    have hg_bdd : ∀ m : ℕ, ∀ z ∈ K j, 0 ≤ g_seq m z ∧ g_seq m z ≤ Real.exp ((k : ℝ) / 2) := by
      intro m z hz
      refine ⟨mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le, ?_⟩
      have h1 : (1 + ‖z‖ ^ 2) ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), Real.rpow_one]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
      have h2 : Real.exp (-ψ k (shift m) z / 2) ≤ Real.exp ((k : ℝ) / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hlo := (hψ_bdd j k (shift m) (hshift_gt m).le z hz).1
        linarith
      calc g_seq m z
          ≤ 1 * Real.exp (-ψ k (shift m) z / 2) := mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-ψ k (shift m) z / 2) := one_mul _
        _ ≤ Real.exp ((k : ℝ) / 2) := h2
    have hg_lim : ∀ z ∈ K j, Filter.Tendsto (fun m => g_seq m z) Filter.atTop (𝓝 (g z)) := by
      intro z hz
      have hz_union : z ∈ (⋃ ν, U ν) := hU_union.symm ▸ hK_sub_Ω j hz
      have hψ_t : Filter.Tendsto (fun m => ψ k (shift m) z) Filter.atTop
          (𝓝 (PshRegularization.truncEReal k (φ z))) :=
        (hψ_lim k z hz_union).comp (hφ_k_mono.tendsto_atTop.comp (Filter.tendsto_add_atTop_nat (j + 1)))
      have hexp_t : Filter.Tendsto (fun m => Real.exp (-ψ k (shift m) z / 2)) Filter.atTop
          (𝓝 (Real.exp (-PshRegularization.truncEReal k (φ z) / 2))) :=
        (Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousAt.tendsto.comp hψ_t
      exact tendsto_const_nhds.mul hexp_t
    have hwk_shift : ∀ w : PQL2On (K j) p q,
        Filter.Tendsto
          (fun m => ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet (u_raw k (shift m))
            (hu_seq_loc j (shift m) (hshift_gt m)).2
            (hu_seq_loc j (shift m) (hshift_gt m)).1, w⟫_ℂ)
          Filter.atTop
          (𝓝 ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet u_k
            (hu_k_loc.2 (K j) (hK_comp j) (hK_sub_Ω j))
            (hu_k_loc.1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl)), w⟫_ℂ) := by
      intro w
      have ht := (hwk_k j w).comp (Filter.tendsto_add_atTop_nat (j + 1))
      refine ht.congr fun m => ?_
      dsimp only [Function.comp_apply]
      have hgt : j < φ_k (m + (j + 1)) := hshift_gt m
      simp only [hgt, ↓reduceDIte]
      rfl
    have hnorm_shift : ∀ m : ℕ,
        (∫ z in K j, ‖u_raw k (shift m) z‖ ^ 2 * (g_seq m z) ^ 2) ≤ I_f := by
      intro m
      have hint_m : IntegrableOn (fun z => ‖u_raw k (shift m) z‖ ^ 2 * (g_seq m z) ^ 2)
          (K j) volume :=
        integrableOn_sq_mul_bounded (hK_comp j).isClosed.measurableSet
          (hu_seq_loc j (shift m) (hshift_gt m)).2 (hg_meas m) (hg_bdd m)
      have h_ofReal : ENNReal.ofReal (∫ z in K j, ‖u_raw k (shift m) z‖ ^ 2 * (g_seq m z) ^ 2) =
          ∫⁻ z in K j, ENNReal.ofReal (‖u_raw k (shift m) z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
            EReal.exp (-(ψ k (shift m) z : EReal)) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_m
          (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine lintegral_congr fun z => ?_
        exact ennreal_weight_factor (sq_nonneg _) z (ψ k (shift m) z)
      have h_le_enn : ENNReal.ofReal (∫ z in K j, ‖u_raw k (shift m) z‖ ^ 2 * (g_seq m z) ^ 2) ≤
          ENNReal.ofReal I_f := by
        rw [h_ofReal, hIf_eq]
        exact (lintegral_mono' (Measure.restrict_mono (hK_sub_U (hshift_gt m)) le_rfl) le_rfl).trans
          (hu_raw_energy k (shift m))
      exact (ENNReal.ofReal_le_ofReal_iff hIf_nonneg).mp h_le_enn
    have hdct := weighted_lintegral_le_of_dct_weak_limit (hK_comp j)
      (hu_k_loc.1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl))
      (hu_k_loc.2 (K j) (hK_comp j) (hK_sub_Ω j))
      (fun m => hu_seq_loc j (shift m) (hshift_gt m))
      hg_meas hg_bdd hg_lim hwk_shift hnorm_shift
    rw [hIf_eq] at hdct
    refine (le_of_eq ?_).trans hdct
    refine lintegral_congr fun z => ?_
    exact (ennreal_weight_factor (sq_nonneg _) z (PshRegularization.truncEReal k (φ z))).symm
  let u_k : ℕ → PQForm n p q := fun k => Classical.choose (hstep_k k)
  have hu_k_loc : ∀ k, MemEuclidL2LocForm Ω (u_k k) :=
    fun k => (Classical.choose_spec (hstep_k k)).1
  have hu_k_dbar : ∀ k, IsDistributionalDbar Ω (u_k k) f :=
    fun k => (Classical.choose_spec (hstep_k k)).2.1
  have hu_k_energy : ∀ k j,
      (∫⁻ z in K j, ENNReal.ofReal (‖u_k k z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
          EReal.exp (-(PshRegularization.truncEReal k (φ z) : EReal))) ≤ I_f_enn :=
    fun k j => (Classical.choose_spec (hstep_k k)).2.2 j
  have htrunc0_le_M : ∀ j, ∀ z ∈ K j, PshRegularization.truncEReal 0 (φ z) ≤ M j := by
    intro j z hz
    have hz_union : z ∈ (⋃ ν, U ν) := hU_union.symm ▸ hK_sub_Ω j hz
    simpa using le_of_tendsto (hψ_lim 0 z hz_union) (by
      filter_upwards [Filter.eventually_ge_atTop j] with ν hν
      exact (hψ_bdd j 0 ν hν z hz).2)
  have hu_k_seq_loc : ∀ j k, j < k →
      AEStronglyMeasurable (u_k k) (volume.restrict (K j)) ∧
      IntegrableOn (fun z => ‖u_k k z‖ ^ 2) (K j) volume := fun j k _ =>
    ⟨(hu_k_loc k).1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl),
      (hu_k_loc k).2 (K j) (hK_comp j) (hK_sub_Ω j)⟩
  have hbdd_final : ∀ j k, j < k → (∫ z in K j, ‖u_k k z‖ ^ 2) ≤ C j ^ 2 := by
    intro j k hjk
    refine hL2_of_energy j (u_k k) (fun z => PshRegularization.truncEReal k (φ z))
      (hu_k_seq_loc j k hjk).2 ?_ (hu_k_energy k j)
    intro z hz
    exact (PshRegularization.antitone_truncEReal (φ z) (Nat.zero_le k)).trans
      (by simpa using htrunc0_le_M j z hz)
  obtain ⟨θ, u, hu_loc, hθ_mono, hwk_final⟩ :=
    patch_weak_limits hK_comp hK_mono hK_union hK_cov u_k hu_k_seq_loc C hC_nonneg hbdd_final
  have hu_dbar : IsDistributionalDbar Ω u f := by
    refine isDistributionalDbar_of_weak_exhaustion hU_open hU_bdd hU_mono hU_sub hU_union
      (u_seq := fun r => u_k (θ r)) hu_loc ?_ ?_ ?_
    · intro j m hjm
      exact hu_k_seq_loc j (θ m) (lt_of_lt_of_le hjm (hθ_mono.id_le m))
    · intro m
      exact isDistributionalDbar_mono (hU_sub_Ω m) (hu_k_dbar (θ m))
    · intro j w
      refine (hwk_final j w).congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (j + 1)] with m hm
      have hjm : j < m := hm
      have hjθ : j < θ m := lt_of_lt_of_le hjm (hθ_mono.id_le m)
      simp only [hjm, hjθ, ↓reduceDIte]
      rfl
  have hu_energy_Kj_m : ∀ j m : ℕ,
      (∫⁻ z in K j, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
          EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal))) ≤ I_f_enn := by
    intro j m
    let N₀ : ℕ := max m (j + 1)
    let shift : ℕ → ℕ := fun r => θ (r + N₀)
    have hshift_gt : ∀ r : ℕ, j < shift r := fun r =>
      lt_of_lt_of_le (Nat.lt_succ_self j)
        (((le_max_right m (j + 1)).trans (Nat.le_add_left N₀ r)).trans (hθ_mono.id_le (r + N₀)))
    have hshift_ge_m : ∀ r : ℕ, m ≤ shift r := fun r =>
      (le_max_left m (j + 1)).trans ((Nat.le_add_left N₀ r).trans (hθ_mono.id_le (r + N₀)))
    let gm : Cn n → ℝ := fun z =>
      (1 + ‖z‖ ^ 2) ^ (-1 : ℝ) * Real.exp (-PshRegularization.truncEReal m (φ z) / 2)
    have hgm_meas : AEStronglyMeasurable gm (volume.restrict (K j)) :=
      aestronglyMeasurable_weight_sqrt
        (aestronglyMeasurable_truncEReal hΩ_open (hK_comp j).isClosed.measurableSet (hK_sub_Ω j) hφ_er m)
    have hgm_bdd : ∀ z ∈ K j, 0 ≤ gm z ∧ gm z ≤ Real.exp ((m : ℝ) / 2) := by
      intro z hz
      refine ⟨mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le, ?_⟩
      have h1 : (1 + ‖z‖ ^ 2) ^ (-1 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), Real.rpow_one]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
      have h2 : Real.exp (-PshRegularization.truncEReal m (φ z) / 2) ≤ Real.exp ((m : ℝ) / 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hlo := neg_le_truncEReal_of_lt_top_aux (k := (m : ℝ)) (hφ_er.2.1 z (hK_sub_Ω j hz))
        linarith
      calc gm z
          ≤ 1 * Real.exp (-PshRegularization.truncEReal m (φ z) / 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = Real.exp (-PshRegularization.truncEReal m (φ z) / 2) := one_mul _
        _ ≤ Real.exp ((m : ℝ) / 2) := h2
    have hwk_shift : ∀ w : PQL2On (K j) p q,
        Filter.Tendsto
          (fun r => ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet (u_k (shift r))
            (hu_k_seq_loc j (shift r) (hshift_gt r)).2
            (hu_k_seq_loc j (shift r) (hshift_gt r)).1, w⟫_ℂ)
          Filter.atTop
          (𝓝 ⟪restrictPQL2On (K j) (hK_comp j).isClosed.measurableSet u
            (hu_loc.2 (K j) (hK_comp j) (hK_sub_Ω j))
            (hu_loc.1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl)), w⟫_ℂ) := by
      intro w
      have ht := (hwk_final j w).comp (Filter.tendsto_add_atTop_nat N₀)
      refine ht.congr fun r => ?_
      dsimp only [Function.comp_apply]
      have hgt : j < θ (r + N₀) := hshift_gt r
      simp only [hgt, ↓reduceDIte]
      rfl
    have hnorm_shift : ∀ r : ℕ,
        (∫ z in K j, ‖u_k (shift r) z‖ ^ 2 * (gm z) ^ 2) ≤ I_f := by
      intro r
      have hint_r : IntegrableOn (fun z => ‖u_k (shift r) z‖ ^ 2 * (gm z) ^ 2) (K j) volume :=
        integrableOn_sq_mul_bounded (hK_comp j).isClosed.measurableSet
          (hu_k_seq_loc j (shift r) (hshift_gt r)).2 hgm_meas hgm_bdd
      have h_ofReal : ENNReal.ofReal (∫ z in K j, ‖u_k (shift r) z‖ ^ 2 * (gm z) ^ 2) =
          ∫⁻ z in K j, ENNReal.ofReal (‖u_k (shift r) z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
            EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal)) := by
        rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_r
          (Filter.Eventually.of_forall fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        refine lintegral_congr fun z => ?_
        exact ennreal_weight_factor (sq_nonneg _) z (PshRegularization.truncEReal m (φ z))
      have h_le_enn : ENNReal.ofReal (∫ z in K j, ‖u_k (shift r) z‖ ^ 2 * (gm z) ^ 2) ≤
          ENNReal.ofReal I_f := by
        rw [h_ofReal, hIf_eq]
        have hmono : (∫⁻ z in K j, ENNReal.ofReal (‖u_k (shift r) z‖ ^ 2 *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
            EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal))) ≤
            ∫⁻ z in K j, ENNReal.ofReal (‖u_k (shift r) z‖ ^ 2 *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
            EReal.exp (-(PshRegularization.truncEReal (shift r) (φ z) : EReal)) := by
          refine lintegral_mono fun z => ?_
          have h1 : PshRegularization.truncEReal (shift r) (φ z) ≤
              PshRegularization.truncEReal m (φ z) :=
            PshRegularization.antitone_truncEReal (φ z) (hshift_ge_m r)
          have h2 : EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal)) ≤
              EReal.exp (-(PshRegularization.truncEReal (shift r) (φ z) : EReal)) :=
            EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr h1))
          exact mul_le_mul_of_nonneg_left h2 zero_le
        exact hmono.trans (hu_k_energy (shift r) j)
      exact (ENNReal.ofReal_le_ofReal_iff hIf_nonneg).mp h_le_enn
    have hdct := weighted_lintegral_le_of_dct_weak_limit (hK_comp j)
      (hu_loc.1.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl))
      (hu_loc.2 (K j) (hK_comp j) (hK_sub_Ω j))
      (fun r => hu_k_seq_loc j (shift r) (hshift_gt r))
      (fun _ => hgm_meas) (fun _ => hgm_bdd) (fun _ _ => tendsto_const_nhds)
      hwk_shift hnorm_shift
    rw [hIf_eq] at hdct
    refine (le_of_eq ?_).trans hdct
    refine lintegral_congr fun z => ?_
    exact (ennreal_weight_factor (sq_nonneg _) z (PshRegularization.truncEReal m (φ z))).symm
  have hu_base_aem : AEMeasurable (fun z => ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)))
      (volume.restrict Ω) := by
    have h1 : Continuous (fun z : Cn n => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) :=
      (continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
        Or.inl (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'
    have h2 : AEStronglyMeasurable (fun z => ‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ))
        (volume.restrict Ω) :=
      (hu_loc.1.norm.pow 2).mul h1.aestronglyMeasurable
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable h2.aemeasurable
  have hu_energy_Kj : ∀ j : ℕ,
      (∫⁻ z in K j, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
        I_f_enn := by
    intro j
    let F : ℕ → Cn n → ℝ≥0∞ := fun m z =>
      ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
        EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal))
    have hF_meas : ∀ m : ℕ, AEMeasurable (F m) (volume.restrict (K j)) := by
      intro m
      refine (hu_base_aem.mono_measure (Measure.restrict_mono (hK_sub_Ω j) le_rfl)).mul ?_
      have h_eq : (fun z => EReal.exp (-(PshRegularization.truncEReal m (φ z) : EReal))) =
          fun z => ENNReal.ofReal (Real.exp (-PshRegularization.truncEReal m (φ z))) := by
        ext z; rw [← EReal.coe_neg, EReal.exp_coe]
      rw [h_eq]
      have htm := aestronglyMeasurable_truncEReal hΩ_open (hK_comp j).isClosed.measurableSet
        (hK_sub_Ω j) hφ_er m
      exact (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp continuous_neg).measurable).comp_aemeasurable htm.aemeasurable
    have hF_mono : ∀ᵐ z ∂(volume.restrict (K j)), Monotone fun m => F m z := by
      refine Filter.Eventually.of_forall fun z m₁ m₂ hm => ?_
      dsimp only [F]
      have h1 : PshRegularization.truncEReal m₂ (φ z) ≤ PshRegularization.truncEReal m₁ (φ z) :=
        PshRegularization.antitone_truncEReal (φ z) hm
      have h2 : EReal.exp (-(PshRegularization.truncEReal m₁ (φ z) : EReal)) ≤
          EReal.exp (-(PshRegularization.truncEReal m₂ (φ z) : EReal)) :=
        EReal.exp_le_exp_iff.mpr (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe_iff.mpr h1))
      exact mul_le_mul_of_nonneg_left h2 zero_le
    have hF_sup : (fun z => ⨆ m, F m z) =ᵐ[volume.restrict (K j)]
        fun z => ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z) := by
      filter_upwards [ae_restrict_mem (hK_comp j).isClosed.measurableSet] with z hz
      dsimp only [F]
      rw [← ENNReal.mul_iSup, PshRegularization.iSup_exp_neg_truncEReal (hφ_er.2.1 z (hK_sub_Ω j hz))]
    rw [← lintegral_congr_ae hF_sup, lintegral_iSup' hF_meas hF_mono]
    exact iSup_le fun m => hu_energy_Kj_m j m
  refine ⟨u, hu_loc, hu_dbar, ?_⟩
  let G : Cn n → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)
  have hG_meas : AEMeasurable G (volume.restrict Ω) := by
    have h_sup_meas : AEMeasurable (fun z => ⨆ m : ℕ,
        ENNReal.ofReal (Real.exp (-PshRegularization.truncEReal m (φ z)))) (volume.restrict Ω) := by
      refine AEMeasurable.iSup fun m => ?_
      have htm : AEStronglyMeasurable (fun z => PshRegularization.truncEReal m (φ z))
          (volume.restrict Ω) :=
        aestronglyMeasurable_truncEReal hΩ_open hΩ_open.measurableSet Set.Subset.rfl hφ_er m
      exact (ENNReal.continuous_ofReal.measurable.comp
        (Real.continuous_exp.comp continuous_neg).measurable).comp_aemeasurable htm.aemeasurable
    have h_exp_eq : (fun z => EReal.exp (-φ z)) =ᵐ[volume.restrict Ω]
        fun z => ⨆ m : ℕ, ENNReal.ofReal (Real.exp (-PshRegularization.truncEReal m (φ z))) := by
      filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
      rw [← PshRegularization.iSup_exp_neg_truncEReal (hφ_er.2.1 z hz)]
      simp_rw [← EReal.coe_neg, EReal.exp_coe]
    exact hu_base_aem.mul (h_sup_meas.congr h_exp_eq.symm)
  have hKj_meas : ∀ j : ℕ, AEMeasurable ((K j).indicator G) (volume.restrict Ω) :=
    fun j => hG_meas.indicator (hK_comp j).isClosed.measurableSet
  have hKj_mono : ∀ᵐ z ∂(volume.restrict Ω), Monotone fun j => (K j).indicator G z :=
    Filter.Eventually.of_forall fun z j₁ j₂ hj =>
      Set.indicator_le_indicator_of_subset (hK_mono hj) (fun _ => zero_le) z
  have hKj_sup : (fun z => ⨆ j : ℕ, (K j).indicator G z) =ᵐ[volume.restrict Ω] G := by
    filter_upwards [ae_restrict_mem hΩ_open.measurableSet] with z hz
    obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hK_union.symm ▸ hz)
    refine le_antisymm (iSup_le fun j => Set.indicator_le_self _ _ _) ?_
    refine le_iSup_of_le j₀ ?_
    rw [Set.indicator_of_mem hj₀]
  have h_eq_ind : ∀ j : ℕ, (∫⁻ z in Ω, (K j).indicator G z) = ∫⁻ z in K j, G z := by
    intro j
    rw [lintegral_indicator (hK_comp j).isClosed.measurableSet,
      Measure.restrict_restrict (hK_comp j).isClosed.measurableSet,
      Set.inter_eq_left.mpr (hK_sub_Ω j)]
  rw [← lintegral_congr_ae hKj_sup, lintegral_iSup' hKj_meas hKj_mono]
  refine iSup_le fun j => ?_
  rw [h_eq_ind j]
  exact hu_energy_Kj j

/-- Hörmander's weighted `L²` existence theorem (`found:W9-hormander`) for general `EReal`-valued
plurisubharmonic weights (`Standard.Psh.IsERealPshOn Ω φ`) on an arbitrary pseudoconvex open
set `Ω ⊆ ℂⁿ`. -/
theorem hormander_ereal_full {n p q : ℕ} {Ω : Set (Cn n)}
    (hΩ : CConvexGromov.IsPseudoconvex Ω)
    {φ : Cn n → EReal} (hφ : Standard.Psh.IsERealPshOn Ω φ)
    (hp : p ≤ n) (hq : q < n) {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form Ω φ f) (hf_dbar : IsDistributionalDbar Ω f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm Ω u ∧
      IsDistributionalDbar Ω u f ∧
      (∫⁻ z in Ω, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
        ∫⁻ z in Ω, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
  classical
  obtain ⟨hbot_open, hprop_open, hdisj, hunion, hpc_prop, hpsh_prop, hf_bot0⟩ :=
    PshRegularization.split_ereal_psh_components hΩ hφ
  let Ω_bot : Set (Cn n) := PshRegularization.botCompSet Ω φ
  let Ω_prop : Set (Cn n) := PshRegularization.properCompSet Ω φ
  have hprop_sub : Ω_prop ⊆ Ω := fun _ hz => hz.1
  have hbot_sub : Ω_bot ⊆ Ω := fun _ hz => hz.1
  have hf_prop_l2 : MemWeightedL2Form Ω_prop φ f :=
    ⟨hf_l2.1.mono_measure (Measure.restrict_mono hprop_sub le_rfl),
      (lintegral_mono' (Measure.restrict_mono hprop_sub le_rfl) le_rfl).trans_lt hf_l2.2⟩
  have hf_prop_dbar : IsDistributionalDbar Ω_prop f 0 :=
    isDistributionalDbar_mono hprop_sub hf_dbar
  obtain ⟨u_prop, hu_prop_loc, hu_prop_dbar, hu_prop_le⟩ :=
    hormander_ereal_proper hpc_prop hpsh_prop hp hq hf_prop_l2 hf_prop_dbar
  let u : PQForm n p q := fun z => if z ∈ Ω_prop then u_prop z else 0
  have hu_bot_zero : ∀ z ∈ Ω_bot, u z = 0 := fun z hz => by
    have hnot : z ∉ Ω_prop := Set.disjoint_left.mp hdisj hz
    simp [u, hnot]
  have hu_prop_eq : ∀ z ∈ Ω_prop, u z = u_prop z := fun z hz => by
    simp [u, hz]
  have hu_loc : MemEuclidL2LocForm Ω u := by
    refine ⟨?_, ?_⟩
    · rw [← hunion, aestronglyMeasurable_union_iff]
      constructor
      · refine aestronglyMeasurable_zero.congr ?_
        filter_upwards [ae_restrict_mem hbot_open.measurableSet] with z hz
        exact (hu_bot_zero z hz).symm
      · refine hu_prop_loc.1.congr ?_
        filter_upwards [ae_restrict_mem hprop_open.measurableSet] with z hz
        exact (hu_prop_eq z hz).symm
    · intro K hK_comp hK_sub
      have hK_prop_eq : K ∩ Ω_prop = K ∩ Ω_botᶜ := by
        ext z
        constructor
        · rintro ⟨hzK, hzP⟩
          exact ⟨hzK, fun hzB => Set.disjoint_left.mp hdisj hzB hzP⟩
        · rintro ⟨hzK, hzNB⟩
          have hzΩ : z ∈ Ω := hK_sub hzK
          rcases (hunion.symm ▸ hzΩ : z ∈ Ω_bot ∪ Ω_prop) with hzB | hzP
          · exact False.elim (hzNB hzB)
          · exact ⟨hzK, hzP⟩
      have hK_prop_comp : IsCompact (K ∩ Ω_prop) := by
        rw [hK_prop_eq]
        exact hK_comp.inter_right hbot_open.isClosed_compl
      have hint_prop : IntegrableOn (fun z => ‖u z‖ ^ 2) (K ∩ Ω_prop) volume := by
        refine (hu_prop_loc.2 (K ∩ Ω_prop) hK_prop_comp Set.inter_subset_right).congr ?_
        filter_upwards [ae_restrict_mem hK_prop_comp.isClosed.measurableSet] with z hz
        rw [hu_prop_eq z hz.2]
      have hint_bot : IntegrableOn (fun z => ‖u z‖ ^ 2) (K ∩ Ω_bot) volume := by
        refine (integrableOn_zero (μ := volume) (s := K ∩ Ω_bot) :
            IntegrableOn (fun _ => (0 : ℝ)) (K ∩ Ω_bot) volume).congr ?_
        filter_upwards [ae_restrict_mem (hK_comp.isClosed.measurableSet.inter hbot_open.measurableSet)]
          with z hz
        rw [hu_bot_zero z hz.2, norm_zero, sq, mul_zero]
      have hK_eq : K = (K ∩ Ω_prop) ∪ (K ∩ Ω_bot) := by
        ext z
        constructor
        · intro hzK
          rcases (hunion.symm ▸ hK_sub hzK : z ∈ Ω_bot ∪ Ω_prop) with hzB | hzP
          · exact Or.inr ⟨hzK, hzB⟩
          · exact Or.inl ⟨hzK, hzP⟩
        · rintro (⟨hzK, _⟩ | ⟨hzK, _⟩) <;> exact hzK
      rw [hK_eq]
      exact hint_prop.union hint_bot
  have hu_dbar : IsDistributionalDbar Ω u f := by
    intro I J ψ hψ
    let ψ_prop : Cn n → ℂ := fun z => if z ∈ Ω_prop then ψ z else 0
    have hψ_prop_ev : ∀ z ∈ Ω_prop, ψ_prop =ᶠ[𝓝 z] ψ := fun z hz => by
      filter_upwards [hprop_open.mem_nhds hz] with w hw
      dsimp only [ψ_prop]
      split_ifs with h
      · rfl
      · exact False.elim (h hw)
    have hψ_prop_cd : ContDiff ℝ ∞ ψ_prop := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzP : z ∈ Ω_prop
      · exact hψ.1.contDiffAt.congr_of_eventuallyEq (hψ_prop_ev z hzP)
      · by_cases hzB : z ∈ Ω_bot
        · have hev : ψ_prop =ᶠ[𝓝 z] 0 := by
            filter_upwards [hbot_open.mem_nhds hzB] with w hw
            have hnot : w ∉ Ω_prop := Set.disjoint_left.mp hdisj hw
            simp [ψ_prop, hnot]
          exact contDiffAt_const.congr_of_eventuallyEq hev
        · have hz_not_Ω : z ∉ Ω := by
            intro hzΩ
            rcases (hunion.symm ▸ hzΩ : z ∈ Ω_bot ∪ Ω_prop) with hB | hP
            · exact hzB hB
            · exact hzP hP
          have hz_not_ts : z ∉ tsupport ψ := fun h => hz_not_Ω (hψ.2.2 h)
          have hψ0 : ψ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hz_not_ts
          have hev : ψ_prop =ᶠ[𝓝 z] 0 := by
            filter_upwards [hψ0] with w hw
            change (if w ∈ Ω_prop then ψ w else 0) = 0
            split_ifs <;> simp [hw]
          exact contDiffAt_const.congr_of_eventuallyEq hev
    have hK_ts : IsCompact (tsupport ψ ∩ Ω_botᶜ) :=
      hψ.2.1.inter_right hbot_open.isClosed_compl
    have hsupp_sub : Function.support ψ_prop ⊆ tsupport ψ ∩ Ω_botᶜ := by
      intro z hz
      rw [Function.mem_support] at hz
      by_cases hzP : z ∈ Ω_prop
      · have hψnz : ψ z ≠ 0 := by simpa [ψ_prop, hzP] using hz
        exact ⟨subset_tsupport ψ hψnz, fun hzB => Set.disjoint_left.mp hdisj hzB hzP⟩
      · exact False.elim (hz (by simp [ψ_prop, hzP]))
    have hψ_prop_cs : HasCompactSupport ψ_prop :=
      HasCompactSupport.of_support_subset_isCompact hK_ts hsupp_sub
    have hψ_prop_ts_sub : tsupport ψ_prop ⊆ Ω_prop := by
      have hts_sub : tsupport ψ_prop ⊆ tsupport ψ ∩ Ω_botᶜ :=
        closure_minimal hsupp_sub ((isClosed_tsupport ψ).inter hbot_open.isClosed_compl)
      intro z hz
      obtain ⟨hz_ts, hzNB⟩ := hts_sub hz
      rcases (hunion.symm ▸ hψ.2.2 hz_ts : z ∈ Ω_bot ∪ Ω_prop) with hzB | hzP
      · exact False.elim (hzNB hzB)
      · exact hzP
    have hψ_prop_test : CConvexGromov.IsTestFn Ω_prop ψ_prop :=
      ⟨hψ_prop_cd, hψ_prop_cs, hψ_prop_ts_sub⟩
    have hΩ_union_swap : Ω = Ω_prop ∪ Ω_bot := by rw [← hunion, Set.union_comm]
    have hLHS : (∫ z in Ω, PQForm.coeff f I J z * ψ z) =
        ∫ z in Ω_prop, PQForm.coeff f I J z * ψ_prop z := by
      rw [hΩ_union_swap]
      have heq1 : (∫ z in Ω_prop ∪ Ω_bot, PQForm.coeff f I J z * ψ z) =
          ∫ z in Ω_prop, PQForm.coeff f I J z * ψ z := by
        refine integral_union_eq_left_of_ae ?_
        filter_upwards [hf_bot0 hf_l2] with z hz
        simp [PQForm.coeff, hz]
      rw [heq1]
      refine setIntegral_congr_fun hprop_open.measurableSet fun z hz => ?_
      simp [ψ_prop, hz]
    have hRHS : ∀ k : {i // i ∈ J.1},
        (∫ z in Ω, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
          ∫ z in Ω_prop, PQForm.coeff u_prop I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ_prop z := by
      intro k
      rw [hΩ_union_swap]
      have heq1 : (∫ z in Ω_prop ∪ Ω_bot,
            PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z) =
          ∫ z in Ω_prop, PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z * dzbar k.1 ψ z := by
        refine integral_union_eq_left_of_ae ?_
        filter_upwards [ae_restrict_mem hbot_open.measurableSet] with z hz
        simp [PQForm.coeff, hu_bot_zero z hz]
      rw [heq1]
      refine setIntegral_congr_fun hprop_open.measurableSet fun z hz => ?_
      have hdz_eq : dzbar k.1 ψ_prop z = dzbar k.1 ψ z := by
        rw [dzbar_eq_dbarPartial, dzbar_eq_dbarPartial,
          CConvexGromov.dbarPartial_eq, CConvexGromov.dbarPartial_eq]
        dsimp only
        rw [(hψ_prop_ev z hz).fderiv_eq]
      have hu_c : PQForm.coeff u I (MultiIdx.erase J k.1 k.2) z =
          PQForm.coeff u_prop I (MultiIdx.erase J k.1 k.2) z :=
        congrArg (fun v => FormFiber.coeff v I (MultiIdx.erase J k.1 k.2)) (hu_prop_eq z hz)
      rw [hu_c, hdz_eq]
    rw [hLHS]
    simp_rw [hRHS]
    exact hu_prop_dbar I J ψ_prop hψ_prop_test
  refine ⟨u, hu_loc, hu_dbar, ?_⟩
  rw [← hunion, lintegral_union hprop_open.measurableSet hdisj,
    lintegral_union hprop_open.measurableSet hdisj]
  have hbot_le : (∫⁻ z in Ω_bot,
      ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
      ∫⁻ z in Ω_bot, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
    have hbot_zero : (∫⁻ z in Ω_bot,
        ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) = 0 := by
      have h_ae : (fun z =>
          ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z))
          =ᵐ[volume.restrict Ω_bot] 0 := by
        filter_upwards [ae_restrict_mem hbot_open.measurableSet] with z hz
        simp [hu_bot_zero z hz]
      calc (∫⁻ z in Ω_bot,
            ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z))
          = ∫⁻ _ in Ω_bot, (0 : ℝ≥0∞) := lintegral_congr_ae h_ae
        _ = 0 := lintegral_zero
    rw [hbot_zero]
    exact zero_le
  have hprop_le : (∫⁻ z in Ω_prop,
      ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) * EReal.exp (-φ z)) ≤
      ∫⁻ z in Ω_prop, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-φ z) := by
    refine (le_of_eq ?_).trans hu_prop_le
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hprop_open.measurableSet] with z hz
    rw [hu_prop_eq z hz]
  exact add_le_add hbot_le hprop_le

end Catlin.Standard.DbarTheory.Hormander.LimitSolve

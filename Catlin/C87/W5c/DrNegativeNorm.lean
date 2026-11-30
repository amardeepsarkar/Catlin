import Catlin.C87.W5a.Forms
import Catlin.C87.W5a.TangentialSobolev
import Catlin.C87.W5a.ChartCoeffMem
import Catlin.C87.W5b.FrameOps
import Catlin.C87.W5c.FourierCommutator
import Catlin.C87.W5c.FourierDecayUniform
import Catlin.Cited.FourierL2
import Catlin.Cited.SmoothUrysohn

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin

namespace Catlin.C87

section DrNegativeNormHelpers

open MeasureTheory

/-- If `a` vanishes on `H_- \ Φ(K)` with `K ⊆ V` compact, then `Df(y) = 0` at every
`y ∈ H_- \ Φ(K)`. -/
private lemma drn_fderiv_zero_outside_support {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {K : Set (Cn n)} (hK : IsCompact K) (hKV : K ⊆ chart.V)
    {a : ChartSpace n → ℂ}
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0)
    {y : ChartSpace n} (hyH : y ∈ halfSpaceClosed (2 * n - 1)) (hyK : y ∉ chart.Φ '' K) :
    fderiv ℝ a y = 0 := by
  by_cases hdiff : DifferentiableAt ℝ a y
  · have hK_img : IsCompact (chart.Φ '' K) :=
      hK.image_of_continuousOn (chart.smooth_Φ.continuousOn.mono (hKV.trans chart.V_sub_W))
    have hU_open : IsOpen (chart.Φ '' K)ᶜ := hK_img.isClosed.isOpen_compl
    have hyU : y ∈ (chart.Φ '' K)ᶜ := hyK
    have hdir : ∀ v : ChartSpace n, v.2 ≤ 0 → fderiv ℝ a y v = 0 := by
      intro v hv
      have hcont : Continuous (fun t : ℝ => y + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hm : (chart.Φ '' K)ᶜ ∈ 𝓝 (y + (0 : ℝ) • v) := by
        simpa [zero_smul, add_zero] using hU_open.mem_nhds hyU
      have hnhds : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y + t • v ∈ (chart.Φ '' K)ᶜ :=
        hcont.continuousAt.eventually hm
      have hev : (fun t : ℝ => a (y + t • v)) =ᶠ[𝓝[≥] (0 : ℝ)] fun _ => (0 : ℂ) := by
        filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with t htU ht0
        have hyH' : y + t • v ∈ halfSpaceClosed (2 * n - 1) := by
          change (y + t • v).2 ≤ 0
          have hy2 : y.2 ≤ 0 := hyH
          have h0t : 0 ≤ t := ht0
          simp only [Prod.snd_add]
          exact add_nonpos hy2 (mul_nonpos_of_nonneg_of_nonpos h0t hv)
        exact ha_supp (y + t • v) hyH' htU
      have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
        simpa using this
      have hdiff' : HasFDerivAt a (fderiv ℝ a y) (y + (0 : ℝ) • v) := by
        simpa using hdiff.hasFDerivAt
      have hderiv0 : HasDerivAt (fun t : ℝ => a (y + t • v)) (fderiv ℝ a y v) 0 :=
        hdiff'.comp_hasDerivAt 0 hline
      have hd1 : HasDerivWithinAt (fun t : ℝ => a (y + t • v)) (fderiv ℝ a y v) (Set.Ici 0) 0 :=
        hderiv0.hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun t : ℝ => a (y + t • v)) 0 (Set.Ici 0) 0 :=
        (hasDerivWithinAt_const (0 : ℝ) (Set.Ici (0 : ℝ)) (0 : ℂ)).congr_of_eventuallyEq
          hev (by simpa using ha_supp y hyH hyK)
      have heq_clm := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq hd1 hd2
      simpa using congrArg (fun T : ℝ →L[ℝ] ℂ => T 1) heq_clm
    refine ContinuousLinearMap.ext fun v => ?_
    rcases le_or_gt v.2 0 with hv | hv
    · simp [hdir v hv]
    · have hneg : (-v).2 ≤ 0 := by simp; linarith
      have := hdir (-v) hneg
      rw [map_neg, neg_eq_zero] at this
      simp [this]
  · exact fderiv_zero_of_not_differentiableAt hdiff

/-- Smoothness and compact support for products `(χ₀ y : ℂ) * g y` when `g` is smooth on
`Φ(W)` and `tsupport χ₀ ⊆ Φ(W)`. -/
private lemma drn_contDiff_cutoff_mul {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {χ₀ : ChartSpace n → ℝ}
    (hχ₀_sm : ContDiff ℝ ∞ χ₀) (hχ₀_supp : HasCompactSupport χ₀)
    (hχ₀_tsupp : tsupport χ₀ ⊆ chart.Φ '' chart.W)
    {g : ChartSpace n → ℂ} (hg : ContDiffOn ℝ ∞ g (chart.Φ '' chart.W)) :
    ContDiff ℝ ∞ (fun y => (χ₀ y : ℂ) * g y) ∧
      HasCompactSupport (fun y => (χ₀ y : ℂ) * g y) ∧
      tsupport (fun y => (χ₀ y : ℂ) * g y) ⊆ chart.Φ '' chart.W := by
  have hχc : ContDiff ℝ ∞ (fun y => (χ₀ y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ₀_sm
  have hsm : ContDiff ℝ ∞ (fun y => (χ₀ y : ℂ) * g y) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport χ₀
    · exact hχc.contDiffAt.mul (hg.contDiffAt (chart.isOpen_image.mem_nhds (hχ₀_tsupp hy)))
    · have hev : (fun y => (χ₀ y : ℂ) * g y) =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds hy] with w hw
        have hw0 : χ₀ w = 0 := image_eq_zero_of_notMem_tsupport hw
        simp [hw0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hsub : Function.support (fun y => (χ₀ y : ℂ) * g y) ⊆ tsupport χ₀ := by
    intro y hy
    apply subset_tsupport
    intro h0
    apply hy
    simp [h0]
  have htsub : tsupport (fun y => (χ₀ y : ℂ) * g y) ⊆ tsupport χ₀ :=
    closure_minimal hsub (isClosed_tsupport χ₀)
  exact ⟨hsm, HasCompactSupport.of_support_subset_isCompact hχ₀_supp.isCompact hsub,
    htsub.trans hχ₀_tsupp⟩

/-- Part 2 (Blueprint Step 1): smoothness and compact support of `β`, `β_α`, and the half-space
identity `∂_r a = β L̄_n a - ∑_α β_α ∂_α a` on `H_-`. -/
private lemma drn_decomp {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {χ₀ : ChartSpace n → ℝ}
    (hχ₀_sm : ContDiff ℝ ∞ χ₀) (hχ₀_supp : HasCompactSupport χ₀)
    (hχ₀_tsupp : tsupport χ₀ ⊆ chart.Φ '' chart.W)
    (hχ₀_one : ∀ y ∈ chart.Φ '' closure chart.V, χ₀ y = 1) :
    let β : ChartSpace n → ℂ := fun y =>
      (χ₀ y : ℂ) * ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ)
    let β_α : Fin (2 * n - 1) → ChartSpace n → ℂ := fun α y =>
      (χ₀ y : ℂ) * ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ) *
        conj (ellCoeff chart S.normalIdx
          ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ y)
    let Lbar_n_chart : (ChartSpace n → ℂ) → ChartSpace n → ℂ := fun a y =>
      open Classical in
      if y ∈ chart.Φ '' chart.W then
        ∑ μ : Fin (2 * n),
          conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y
      else 0
    (ContDiff ℝ ∞ β ∧ HasCompactSupport β) ∧
    (∀ α : Fin (2 * n - 1), ContDiff ℝ ∞ (β_α α) ∧ HasCompactSupport (β_α α)) ∧
    (∀ a ∈ ClassC (2 * n - 1),
      (∃ K : Set (Cn n), IsCompact K ∧ K ⊆ chart.V ∧
        ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0) →
      ∀ y ∈ halfSpaceClosed (2 * n - 1),
        partialNormal a y =
          β y * Lbar_n_chart a y -
            ∑ α : Fin (2 * n - 1), β_α α y * partialTangential α a y) := by
  intro β β_α Lbar_n_chart
  have hnu_sm : ContDiffOn ℝ ∞ (fun y => ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ))
      (chart.Φ '' chart.W) := by
    have h1 : ContDiffOn ℝ ∞ (fun y => (nu_r S chart.L (chart.Φinv y) : ℂ)) (chart.Φ '' chart.W) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn
        (chart.adapted.contDiffOn_nu_r.comp chart.smooth_Φinv chart.mapsTo_Φinv)
    have h2 : ContDiffOn ℝ ∞ (fun y => ((nu_r S chart.L (chart.Φinv y) : ℂ)⁻¹))
        (chart.Φ '' chart.W) :=
      h1.inv fun y hy =>
        Complex.ofReal_ne_zero.mpr (chart.adapted.nu_r_ne_zero (chart.mapsTo_Φinv hy))
    simpa only [Complex.ofReal_inv] using h2
  have hβ_props := drn_contDiff_cutoff_mul S chart hχ₀_sm hχ₀_supp hχ₀_tsupp hnu_sm
  have hβα_props : ∀ α : Fin (2 * n - 1),
      ContDiff ℝ ∞ (β_α α) ∧ HasCompactSupport (β_α α) := by
    intro α
    set μ : Fin (2 * n) := ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩
    have hell_conj : ContDiffOn ℝ ∞ (fun y => conj (ellCoeff chart S.normalIdx μ y))
        (chart.Φ '' chart.W) :=
      Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_ellCoeff chart S.normalIdx μ)
    have hmul : ContDiffOn ℝ ∞
        (fun y => ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ) *
          conj (ellCoeff chart S.normalIdx μ y))
        (chart.Φ '' chart.W) :=
      hnu_sm.mul hell_conj
    have hp := drn_contDiff_cutoff_mul S chart hχ₀_sm hχ₀_supp hχ₀_tsupp hmul
    refine ⟨?_, ?_⟩
    · convert hp.1 using 1; ext y; ring
    · convert hp.2.1 using 1; ext y; ring
  refine ⟨⟨hβ_props.1, hβ_props.2.1⟩, hβα_props, ?_⟩
  intro a _ ⟨K, hK, hKV, ha_supp⟩ y hyH
  by_cases hyK : y ∈ chart.Φ '' K
  · have hyV : y ∈ chart.Φ '' closure chart.V :=
      Set.image_mono (hKV.trans subset_closure) hyK
    have hyW : y ∈ chart.Φ '' chart.W :=
      Set.image_mono chart.clV_sub_W hyV
    have hχ1 : χ₀ y = 1 := hχ₀_one y hyV
    have hnu_ne : (nu_r S chart.L (chart.Φinv y) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (chart.adapted.nu_r_ne_zero (chart.mapsTo_Φinv hyW))
    have hLbar : Lbar_n_chart a y =
        ∑ μ : Fin (2 * n), conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y := by
      simp [Lbar_n_chart, hyW]
    have hsum_erase :
        (∑ α : Fin (2 * n - 1),
          conj (ellCoeff chart S.normalIdx
            ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ y) *
            partialTangential α a y) =
        ∑ μ ∈ Finset.univ.erase (chartNormalIdx S.hn),
          conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y := by
      refine Finset.sum_bij (fun (α : Fin (2 * n - 1)) _ =>
          (⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ : Fin (2 * n)))
        (fun α _ => Finset.mem_erase.mpr ⟨by
          intro heq
          have hv := congrArg Fin.val heq
          dsimp [chartNormalIdx] at hv
          omega, Finset.mem_univ _⟩)
        (fun α₁ _ α₂ _ heq => Fin.ext (by simpa using congrArg Fin.val heq))
        (fun μ hμ => by
          rw [Finset.mem_erase] at hμ
          have hne : μ.val ≠ 2 * n - 1 := fun hv => hμ.1 (Fin.ext hv)
          have hlt : μ.val < 2 * n - 1 := by have := μ.isLt; omega
          exact ⟨⟨μ.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        (fun α _ => by
          have hpt : partialChart ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ a y =
              partialTangential α a y := by
            simp [partialChart, partialTangential, chartBasisVec, tangentialUnit, α.isLt]
          rw [hpt])
    have hsplit : (∑ μ : Fin (2 * n), conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y) =
        conj (ellCoeff chart S.normalIdx (chartNormalIdx S.hn) y) *
          partialChart (chartNormalIdx S.hn) a y +
        ∑ α : Fin (2 * n - 1),
          conj (ellCoeff chart S.normalIdx
            ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ y) *
            partialTangential α a y := by
      rw [hsum_erase, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (chartNormalIdx S.hn))]
    have hnorm_p : partialChart (chartNormalIdx S.hn) a y = partialNormal a y := by
      simp [partialChart, partialNormal, chartBasisVec, chartNormalIdx]
    have hell_norm : conj (ellCoeff chart S.normalIdx (chartNormalIdx S.hn) y) =
        (nu_r S chart.L (chart.Φinv y) : ℂ) := by
      rw [ellCoeff_normal_eq_nu_r chart hyW, Complex.conj_ofReal]
    rw [hLbar, hsplit, hnorm_p, hell_norm]
    have hβy : β y = ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ) := by
      simp [β, hχ1]
    have hβαy : ∀ α : Fin (2 * n - 1),
        β_α α y = ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ) *
          conj (ellCoeff chart S.normalIdx
            ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ y) := by
      intro α; simp [β_α, hχ1]
    simp_rw [hβy, hβαy]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hnu_ne, one_mul, Finset.mul_sum]
    simp only [mul_assoc, add_sub_cancel_right]
  · have hf0 : fderiv ℝ a y = 0 := drn_fderiv_zero_outside_support chart hK hKV ha_supp hyH hyK
    have hpn : partialNormal a y = 0 := by simp [partialNormal, hf0]
    have hpt : ∀ α : Fin (2 * n - 1), partialTangential α a y = 0 := fun α => by
      simp [partialTangential, hf0]
    have hpc : ∀ μ : Fin (2 * n), partialChart μ a y = 0 := fun μ => by
      simp [partialChart, hf0]
    have hL0 : Lbar_n_chart a y = 0 := by
      dsimp only [Lbar_n_chart]
      split_ifs <;> simp [hpc]
    simp [hpn, hpt, hL0]

/-- Existence of a smooth cutoff `χ₀ ∈ C_c^∞(Φ(W))` equal to `1` on `Φ(closure V)`. -/
private lemma drn_exists_chi0 {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    ∃ χ₀ : ChartSpace n → ℝ,
      ContDiff ℝ ∞ χ₀ ∧ HasCompactSupport χ₀ ∧
      tsupport χ₀ ⊆ chart.Φ '' chart.W ∧
      ∀ y ∈ chart.Φ '' closure chart.V, χ₀ y = 1 := by
  obtain ⟨χ₀, hsm, hsupp, htsupp, -, V', -, hKV', hV'⟩ :=
    Catlin.Cited.smoothUrysohn_chartSpace chart.isCompact_image_clV chart.isOpen_image
      (Set.image_mono chart.clV_sub_W)
  exact ⟨χ₀, hsm, hsupp, htsupp, fun y hy => hV' y (hKV' hy)⟩

/-- Plancherel identity for `sobolevNormSqL2 0`: `‖g‖_{H^0}² = ∫ ‖g‖²`. -/
private lemma drn_sobolev_zero_eq {d : ℕ} {g : TangentialSpace d → ℂ}
    (hg : MemLp g 2 volume) :
    sobolevNormSqL2 0 (hg.toLp g) = ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g x‖ ^ 2) := by
  have h1 : sobolevNormSqL2 0 (hg.toLp g) =
      ∫⁻ ξ : TangentialSpace d,
        ‖(fourier d (hg.toLp g) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2 := by
    unfold sobolevNormSqL2
    refine lintegral_congr fun ξ => ?_
    rw [mul_zero, Real.rpow_zero, one_mul, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have h2 : (∫⁻ ξ : TangentialSpace d,
        ‖(fourier d (hg.toLp g) : TangentialSpace d → ℂ) ξ‖ₑ ^ 2) =
      ENNReal.ofReal (‖fourier d (hg.toLp g)‖ ^ 2) := by
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h3 : ENNReal.ofReal (‖hg.toLp g‖ ^ 2) =
      ∫⁻ x : TangentialSpace d, ‖((hg.toLp g : L2Rd d) : TangentialSpace d → ℂ) x‖ₑ ^ 2 := by
    rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) ENNReal.ofNat_ne_top
        (Lp.aestronglyMeasurable _)]
    simp only [ENNReal.toReal_ofNat, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, h2, norm_fourier, h3]
  refine lintegral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- Equivalence between `tanNormSqENN 0` and `flatNormSqENN` for `C_c^∞` functions on `ℝ^{d+1}`. -/
private lemma drn_tanNormSqENN_zero_eq_flat {d : ℕ} {g : TangentialSpace d × ℝ → ℂ}
    (hg_sm : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    tanNormSqENN 0 g = flatNormSqENN g := by
  have hslice_sm : ∀ r : ℝ, ContDiff ℝ ∞ (fun x : TangentialSpace d => g (x, r)) := fun r =>
    hg_sm.comp (contDiff_id.prodMk contDiff_const)
  have hslice_supp : ∀ r : ℝ, HasCompactSupport (fun x : TangentialSpace d => g (x, r)) := fun r =>
    HasCompactSupport.intro (hg_supp.isCompact.image continuous_fst) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, r), h, rfl⟩
  have hslice_mem : ∀ r : ℝ, MemLp (fun x : TangentialSpace d => g (x, r)) 2 volume := fun r =>
    ((hslice_supp r).toSchwartzMap (hslice_sm r)).memLp 2 volume
  have h1 : tanNormSqENN 0 g =
      ∫⁻ r in Set.Iic (0 : ℝ), ∫⁻ x : TangentialSpace d, ENNReal.ofReal (‖g (x, r)‖ ^ 2) := by
    unfold tanNormSqENN
    refine setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
    classical
    simp only [sobolevNormSqFn, hslice_mem r, ↓reduceDIte]
    exact drn_sobolev_zero_eq (hslice_mem r)
  have hmeas : Measurable (fun y : TangentialSpace d × ℝ => ENNReal.ofReal (‖g y‖ ^ 2)) :=
    (hg_sm.continuous.norm.pow 2).measurable.ennreal_ofReal
  have hmH : MeasurableSet (halfSpaceClosed d) := (isClosed_halfSpaceClosed d).measurableSet
  rw [h1]
  unfold flatNormSqENN
  rw [← lintegral_indicator hmH, Measure.volume_eq_prod,
    lintegral_prod_symm _ (hmeas.indicator hmH).aemeasurable]
  rw [← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr fun r => ?_
  by_cases hr : r ≤ 0
  · have hmem : r ∈ Set.Iic (0 : ℝ) := hr
    simp only [Set.indicator_of_mem hmem]
    refine lintegral_congr fun x => ?_
    have hmem2 : (x, r) ∈ halfSpaceClosed d := hr
    rw [Set.indicator_of_mem hmem2]
  · have hnot : r ∉ Set.Iic (0 : ℝ) := hr
    simp only [Set.indicator_of_notMem hnot]
    have hzero : (fun x : TangentialSpace d =>
        (halfSpaceClosed d).indicator (fun y => ENNReal.ofReal (‖g y‖ ^ 2)) (x, r)) = 0 := by
      funext x
      rw [Set.indicator_of_notMem (show (x, r) ∉ halfSpaceClosed d from hr), Pi.zero_apply]
    rw [hzero]
    exact (lintegral_zero : ∫⁻ _ : TangentialSpace d, (0 : ℝ≥0∞) = 0).symm

/-- Congruence of `tanNormSqENN` on `halfSpaceOpen (2 * n - 1)`. -/
private lemma drn_tanNormSqENN_congr_halfSpaceOpen {d : ℕ} (t : ℝ)
    {a₁ a₂ : TangentialSpace d × ℝ → ℂ} (heq : Set.EqOn a₁ a₂ (halfSpaceOpen d)) :
    tanNormSqENN t a₁ = tanNormSqENN t a₂ := by
  unfold tanNormSqENN
  rw [← setLIntegral_congr Iio_ae_eq_Iic, ← setLIntegral_congr Iio_ae_eq_Iic]
  refine setLIntegral_congr_fun measurableSet_Iio fun r hr => ?_
  have hslice : (fun x : TangentialSpace d => a₁ (x, r)) = fun x => a₂ (x, r) :=
    funext fun x => heq (Set.mem_Iio.mp hr)
  rw [hslice]

/-- Volume of `{y : ChartSpace n | y.2 = 0}` is zero, so `halfSpaceOpen =ᵐ[volume] halfSpaceClosed`. -/
private lemma drn_halfSpaceOpen_ae_eq_closed (d : ℕ) :
    halfSpaceOpen d =ᵐ[volume] halfSpaceClosed d := by
  have hvol0 : (volume : Measure (TangentialSpace d × ℝ)) {y | y.2 = 0} = 0 := by
    have h : {y : TangentialSpace d × ℝ | y.2 = 0} = Set.univ ×ˢ {(0 : ℝ)} := by
      ext y; simp
    rw [h, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  rw [ae_eq_set]
  refine ⟨?_, ?_⟩
  · have he : halfSpaceOpen d \ halfSpaceClosed d = ∅ := by
      ext y
      simp only [Set.mem_sdiff, mem_halfSpaceOpen_iff, mem_halfSpaceClosed_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      exact le_of_lt
    rw [he, measure_empty]
  · have hs : halfSpaceClosed d \ halfSpaceOpen d = {y : TangentialSpace d × ℝ | y.2 = 0} := by
      ext y
      simp only [Set.mem_sdiff, mem_halfSpaceClosed_iff, mem_halfSpaceOpen_iff, not_lt,
        Set.mem_ofPred_eq]
      exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
    rw [hs, hvol0]

/-- `S.dVg.restrict S.Ω` is a finite measure because `closure S.Ω` is compact and `S.kappa` is
continuous on `closure S.Ω`. -/
private lemma drn_isFiniteMeasure_dVg {n : ℕ} (S : Setting n) :
    IsFiniteMeasure (S.dVg.restrict S.Ω) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ, Setting.dVg, withDensity_apply _ S.isOpen_Ω.measurableSet]
  obtain ⟨M, hM⟩ := S.isCompact_closure.exists_bound_of_continuousOn S.continuousOn_kappa_closure
  have hle : (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z)) ≤
      ∫⁻ _ in closure S.Ω, ENNReal.ofReal M := by
    calc (∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z))
        ≤ ∫⁻ _ in S.Ω, ENNReal.ofReal M :=
          lintegral_mono_ae (ae_restrict_of_forall_mem S.isOpen_Ω.measurableSet fun z hz =>
            ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (hM z (subset_closure hz))))
      _ ≤ ∫⁻ _ in closure S.Ω, ENNReal.ofReal M :=
          lintegral_mono' (Measure.restrict_mono subset_closure le_rfl) le_rfl
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top S.isCompact_closure.measure_lt_top

/-- Scalar `chartCoeffMem` bound extracted via the zero form. -/
private lemma drn_scalar_bound {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {f : Cn n → ℂ}
    (hf_meas : AEStronglyMeasurable f (S.dVg.restrict S.Ω))
    (hf_int : IntegrableOn (fun z => ‖f z‖ ^ 2) S.Ω S.dVg)
    (hf_supp : SupportedInClosure S.Ω chart.V f) :
    ENNReal.ofReal (kappaMin S chart) *
        flatNormSqENN (Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
          (chartIdentify chart f)) ≤
      ENNReal.ofReal (S.scalarNormSq f) :=
  ((chartCoeffMem S chart (u := (0 : PQForm n 0 0)) (SmoothOnClosure.zero S.Ω)
    (SupportedInClosure.zero S.Ω chart.V)).2.2.2 f hf_meas hf_int hf_supp).1

/-- Vanishing of `aAmb` outside `K` and `SupportedInClosure` for `aAmb` and `L̄_n aAmb`. -/
private lemma drn_aAmb_vanish_and_support {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {a : ChartSpace n → ℂ} {K : Set (Cn n)}
    (hK : IsCompact K) (hKV : K ⊆ chart.V)
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0) :
    let aAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then a (chart.Φ z) else 0
    (∀ z ∉ K, aAmb z = 0) ∧
      SupportedInClosure S.Ω chart.V aAmb ∧
      SupportedInClosure S.Ω chart.V ((chart.L S.normalIdx).applyBar aAmb) := by
  intro aAmb
  have hvan : ∀ z ∉ K, aAmb z = 0 := by
    intro z hzK
    dsimp only [aAmb]
    split_ifs with hWcl
    · have hΦH : chart.Φ z ∈ halfSpaceClosed (2 * n - 1) := by
        change (chart.Φ z).2 ≤ 0
        rw [chart.last_eq_r z hWcl.1]
        exact (S.mem_closure_iff z).mp hWcl.2
      have hΦnotK : chart.Φ z ∉ chart.Φ '' K := by
        rintro ⟨z', hz'K, heq⟩
        have hz'W : z' ∈ chart.W := chart.V_sub_W (hKV hz'K)
        have hzz' : z' = z := chart.injOn_Φ hz'W hWcl.1 heq
        exact hzK (hzz' ▸ hz'K)
      exact ha_supp (chart.Φ z) hΦH hΦnotK
    · rfl
  have hsupp1 : SupportedInClosure S.Ω chart.V aAmb := by
    refine (closure_minimal (fun z hz => ?_) hK.isClosed).trans hKV
    by_contra hzK
    exact hz.2 (hvan z hzK)
  have hsupp2 : SupportedInClosure S.Ω chart.V ((chart.L S.normalIdx).applyBar aAmb) := by
    refine (closure_minimal (fun z hz => ?_) hK.isClosed).trans hKV
    by_contra hzK
    have hev : aAmb =ᶠ[𝓝 z] 0 := by
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
      exact hvan w hw
    have hfd : fderiv ℝ aAmb z = 0 := by
      rw [hev.fderiv_eq]
      simp
    have hbar0 : (chart.L S.normalIdx).applyBar aAmb z = 0 := by
      simp [VField.applyBar_def, dzbar, dzbarDir, hfd]
    exact hz.2 hbar0
  exact ⟨hvan, hsupp1, hsupp2⟩

/-- `0 ≤ S.scalarNormSq f` for any `f : Cn n → ℂ`. -/
private lemma drn_scalarNormSq_nonneg {n : ℕ} (S : Setting n) (f : Cn n → ℂ) :
    0 ≤ S.scalarNormSq f :=
  setIntegral_nonneg S.isOpen_Ω.measurableSet fun _ _ => sq_nonneg _

/-- Slice `C_c^∞` extension `aC` of `a ∈ ClassC` supported in `K ⊆ V`. -/
private lemma drn_exists_compact_ext {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {a : ChartSpace n → ℂ} (ha : a ∈ ClassC (2 * n - 1))
    {K : Set (Cn n)} (hKV : K ⊆ chart.V)
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0) :
    ∃ aC : ChartSpace n → ℂ,
      ContDiff ℝ ∞ aC ∧ HasCompactSupport aC ∧ Set.EqOn aC a (halfSpaceClosed (2 * n - 1)) := by
  obtain ⟨aTilde, haTilde⟩ := ha
  obtain ⟨χ₀, hχ₀_sm, hχ₀_supp, _, hχ₀_one⟩ := drn_exists_chi0 S chart
  refine ⟨fun y => (χ₀ y : ℂ) * aTilde y,
    (Complex.ofRealCLM.contDiff.comp hχ₀_sm).mul (aTilde.smooth ⊤),
    ?_, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact hχ₀_supp.isCompact fun y hy => ?_
    apply subset_tsupport
    intro h0
    apply hy
    simp [h0]
  · intro y hyH
    by_cases hyK : y ∈ chart.Φ '' K
    · have hyV : y ∈ chart.Φ '' closure chart.V :=
        Set.image_mono (hKV.trans subset_closure) hyK
      simp [hχ₀_one y hyV, haTilde hyH]
    · have ha0 : a y = 0 := ha_supp y hyH hyK
      have haT0 : aTilde y = 0 := (haTilde hyH).trans ha0
      simp [haT0, ha0]

/-- Bound `S.scalarNormSq aAmb` from below via `kappaMin S chart * flatNormSqENN a`. -/
private lemma drn_flatNormSq_le_scalarNormSq_aAmb {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {a : ChartSpace n → ℂ} (ha : a ∈ ClassC (2 * n - 1))
    {K : Set (Cn n)} (hK : IsCompact K) (hKV : K ⊆ chart.V)
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0) :
    let aAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then a (chart.Φ z) else 0
    ENNReal.ofReal (kappaMin S chart) * flatNormSqENN a ≤ ENNReal.ofReal (S.scalarNormSq aAmb) := by
  intro aAmb
  obtain ⟨aC, haC_sm, haC_supp, haC_eq⟩ := drn_exists_compact_ext S chart ha hKV ha_supp
  obtain ⟨hvan, hsupp1, -⟩ := drn_aAmb_vanish_and_support S chart hK hKV ha_supp
  have hcont_Ω : ContinuousOn aAmb S.Ω := by
    intro z hzΩ
    by_cases hzW : z ∈ chart.W
    · have hU : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
      have hev : aAmb =ᶠ[𝓝 z] fun w => aC (chart.Φ w) := by
        filter_upwards [hU.mem_nhds ⟨hzW, hzΩ⟩] with w hw
        have hwcl : w ∈ chart.W ∩ closure S.Ω := ⟨hw.1, subset_closure hw.2⟩
        have hwH : chart.Φ w ∈ halfSpaceClosed (2 * n - 1) := by
          change (chart.Φ w).2 ≤ 0
          rw [chart.last_eq_r w hw.1]
          exact le_of_lt ((S.isDef.mem_iff w).mp hw.2)
        simp only [aAmb, hwcl, ↓reduceIte, haC_eq hwH]
      have hc : ContinuousAt (fun w => aC (chart.Φ w)) z :=
        (haC_sm.continuous.continuousAt).comp
          ((chart.smooth_Φ.continuousOn.continuousAt (chart.isOpen_W.mem_nhds hzW)))
      exact (hc.congr hev.symm).continuousWithinAt
    · have hzK : z ∉ K := fun hz => hzW (chart.V_sub_W (hKV hz))
      have hev : aAmb =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        exact hvan w hw
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  obtain ⟨B, hB⟩ := haC_sm.continuous.bounded_above_of_compact_support haC_supp
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB 0)
  have hbd : ∀ z ∈ S.Ω, ‖aAmb z‖ ≤ B := by
    intro z hzΩ
    dsimp only [aAmb]
    split_ifs with hWcl
    · have hwH : chart.Φ z ∈ halfSpaceClosed (2 * n - 1) := by
        change (chart.Φ z).2 ≤ 0
        rw [chart.last_eq_r z hWcl.1]
        exact (S.mem_closure_iff z).mp hWcl.2
      rw [← haC_eq hwH]
      exact hB (chart.Φ z)
    · simpa using hB0
  have _ : IsFiniteMeasure (S.dVg.restrict S.Ω) := drn_isFiniteMeasure_dVg S
  have hf_meas : AEStronglyMeasurable aAmb (S.dVg.restrict S.Ω) :=
    hcont_Ω.aestronglyMeasurable S.isOpen_Ω.measurableSet
  have hf_int : IntegrableOn (fun z => ‖aAmb z‖ ^ 2) S.Ω S.dVg := by
    refine Integrable.of_bound ((hf_meas.norm.pow 2)) (B ^ 2) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hzΩ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbd z hzΩ) 2
  have hbound := drn_scalar_bound S chart hf_meas hf_int hsupp1
  have hflat : flatNormSqENN
      (Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1)) (chartIdentify chart aAmb)) =
      flatNormSqENN a := by
    unfold flatNormSqENN
    refine setLIntegral_congr_fun (isClosed_halfSpaceClosed (2 * n - 1)).measurableSet fun y hyH => ?_
    by_cases hyW : y ∈ chart.Φ '' chart.W
    · have hycl : chart.Φinv y ∈ chart.W ∩ closure S.Ω :=
        ⟨chart.mapsTo_Φinv hyW, (S.mem_closure_iff _).mpr (by rw [chart.r_Φinv hyW]; exact hyH)⟩
      rw [Set.indicator_of_mem (show y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) from
        ⟨hyW, hyH⟩), chartIdentify_apply]
      simp only [aAmb, hycl, ↓reduceIte, chart.right_inv hyW]
    · have hyK : y ∉ chart.Φ '' K := fun hy => hyW (Set.image_mono (hKV.trans chart.V_sub_W) hy)
      rw [Set.indicator_of_notMem (fun h => hyW h.1), ha_supp y hyH hyK]
  rwa [hflat] at hbound

/-- Blueprint Step 2: `‖β L̄_n a‖_{-1, tan} ≤ sup |β| κ_min^{-1/2} ‖L̄_n a‖`. -/
private lemma drn_step2_bound {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {β : ChartSpace n → ℂ}
    (hβ_sm : ContDiff ℝ ∞ β) (hβ_supp : HasCompactSupport β)
    (hβ_tsupp : tsupport β ⊆ chart.Φ '' chart.W)
    {a : ChartSpace n → ℂ} (ha : a ∈ ClassC (2 * n - 1))
    {K : Set (Cn n)} (hK : IsCompact K) (hKV : K ⊆ chart.V)
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0) :
    let aAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then a (chart.Φ z) else 0
    let Lbar_n_chart : (ChartSpace n → ℂ) → ChartSpace n → ℂ := fun a y =>
      open Classical in
      if y ∈ chart.Φ '' chart.W then
        ∑ μ : Fin (2 * n),
          conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y
      else 0
    let M_β : ℝ := sSup (Set.range fun y : ChartSpace n => ‖β y‖)
    tanNormSqENN (-1) (fun y => β y * Lbar_n_chart a y) ≤
      ENNReal.ofReal
        ((M_β * (Real.sqrt (kappaMin S chart))⁻¹ *
          Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb))) ^ 2) := by
  intro aAmb Lbar_n_chart M_β
  obtain ⟨aC, haC_sm, -, haC_eq⟩ := drn_exists_compact_ext S chart ha hKV ha_supp
  obtain ⟨hvan, -, hsupp2⟩ := drn_aAmb_vanish_and_support S chart hK hKV ha_supp
  set f₂ : Cn n → ℂ := (chart.L S.normalIdx).applyBar aAmb
  set g₂ : ChartSpace n → ℂ := fun y => β y * Lbar_n_chart aC y
  have hg₂_sm : ContDiff ℝ ∞ g₂ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport β
    · have hyW : y ∈ chart.Φ '' chart.W := hβ_tsupp hy
      have hev : g₂ =ᶠ[𝓝 y] fun w =>
          β w * ∑ μ : Fin (2 * n), conj (ellCoeff chart S.normalIdx μ w) * partialChart μ aC w := by
        filter_upwards [chart.isOpen_image.mem_nhds hyW] with w hw
        simp [g₂, Lbar_n_chart, hw]
      have hsum_sm : ContDiffOn ℝ ∞
          (fun w => ∑ μ : Fin (2 * n),
            conj (ellCoeff chart S.normalIdx μ w) * partialChart μ aC w)
          (chart.Φ '' chart.W) := by
        refine ContDiffOn.sum fun μ _ => ?_
        have h1 := Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_ellCoeff chart S.normalIdx μ)
        have h2 : ContDiff ℝ ∞ (partialChart μ aC) :=
          ((contDiff_infty_iff_fderiv.1 haC_sm).2.clm_apply (contDiff_const (c := chartBasisVec n μ)))
        exact h1.mul h2.contDiffOn
      exact (hβ_sm.contDiffAt.mul (hsum_sm.contDiffAt (chart.isOpen_image.mem_nhds hyW))).congr_of_eventuallyEq
        hev
    · have hev : g₂ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hy] with w hw
        have h0 : β w = 0 := image_eq_zero_of_notMem_tsupport hw
        simp [g₂, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg₂_supp : HasCompactSupport g₂ := by
    refine HasCompactSupport.of_support_subset_isCompact hβ_supp.isCompact fun y hy => ?_
    apply subset_tsupport
    intro h0
    apply hy
    simp [g₂, h0]
  have ha_open : ∀ y ∈ halfSpaceOpen (2 * n - 1), a =ᶠ[𝓝 y] aC := by
    intro y hy
    filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy] with w hw
    exact (haC_eq (halfSpaceOpen_subset_closed _ hw)).symm
  have hLbar_open : ∀ y ∈ halfSpaceOpen (2 * n - 1),
      Lbar_n_chart a y = Lbar_n_chart aC y := by
    intro y hy
    have hfd : fderiv ℝ a y = fderiv ℝ aC y := (ha_open y hy).fderiv_eq
    have hpc : ∀ μ : Fin (2 * n), partialChart μ a y = partialChart μ aC y := fun μ => by
      simp [partialChart, hfd]
    dsimp only [Lbar_n_chart]
    split_ifs <;> simp [hpc]
  have htan_eq : tanNormSqENN (-1) (fun y => β y * Lbar_n_chart a y) = tanNormSqENN (-1) g₂ := by
    refine drn_tanNormSqENN_congr_halfSpaceOpen (-1) fun y hy => ?_
    rw [hLbar_open y hy]
  have hstep_mono : tanNormSqENN (-1) g₂ ≤ flatNormSqENN g₂ :=
    (tanNormSqENN_mono (by norm_num : (-1 : ℝ) ≤ 0) g₂).trans_eq
      (drn_tanNormSqENN_zero_eq_flat hg₂_sm hg₂_supp)
  have hf₂_chart : ∀ y ∈ chart.Φ '' chart.W ∩ halfSpaceOpen (2 * n - 1),
      f₂ (chart.Φinv y) = Lbar_n_chart aC y := by
    rintro y ⟨hyW, hyO⟩
    set z := chart.Φinv y
    have hzW : z ∈ chart.W := chart.mapsTo_Φinv hyW
    have hzΩ : z ∈ S.Ω := (S.isDef.mem_iff z).mpr (by rw [chart.r_Φinv hyW]; exact hyO)
    have hev : aAmb =ᶠ[𝓝 z] chartUnidentify chart aC := by
      filter_upwards [(chart.isOpen_W.inter S.isOpen_Ω).mem_nhds ⟨hzW, hzΩ⟩] with w hw
      have hwcl : w ∈ chart.W ∩ closure S.Ω := ⟨hw.1, subset_closure hw.2⟩
      have hwH : chart.Φ w ∈ halfSpaceClosed (2 * n - 1) := by
        change (chart.Φ w).2 ≤ 0
        rw [chart.last_eq_r w hw.1]
        exact le_of_lt ((S.isDef.mem_iff w).mp hw.2)
      simp only [aAmb, chartUnidentify, hwcl, ↓reduceIte, haC_eq hwH]
    have hfd : fderiv ℝ aAmb z = fderiv ℝ (chartUnidentify chart aC) z := hev.fderiv_eq
    have hbar_eq : f₂ z = (chart.L S.normalIdx).applyBar (chartUnidentify chart aC) z := by
      simp [f₂, VField.applyBar_def, dzbar, dzbarDir, hfd]
    have hchain := cvfieldChartCoeff_pushforward_chain_rule chart (CVField.ofBar (chart.L S.normalIdx))
      hyW (haC_sm.differentiable (by simp) y)
    have hv_eq : vfieldChartCoeff chart (chart.L S.normalIdx) = ellCoeff chart S.normalIdx := rfl
    simp only [CVField.apply_ofBar, cvfieldChartCoeff_ofBar, hv_eq] at hchain
    rw [hbar_eq, hchain]
    simp [Lbar_n_chart, hyW]
  have hf₂_cont : ContinuousOn f₂ S.Ω := by
    intro z hzΩ
    by_cases hzW : z ∈ chart.W
    · have hU : IsOpen (chart.W ∩ S.Ω) := chart.isOpen_W.inter S.isOpen_Ω
      have hev : f₂ =ᶠ[𝓝 z] fun w =>
          ∑ μ : Fin (2 * n),
            conj (ellCoeff chart S.normalIdx μ (chart.Φ w)) * partialChart μ aC (chart.Φ w) := by
        filter_upwards [hU.mem_nhds ⟨hzW, hzΩ⟩] with w hw
        have hwΦW : chart.Φ w ∈ chart.Φ '' chart.W := ⟨w, hw.1, rfl⟩
        have hwΦO : chart.Φ w ∈ halfSpaceOpen (2 * n - 1) := by
          change (chart.Φ w).2 < 0
          rw [chart.last_eq_r w hw.1]
          exact (S.isDef.mem_iff w).mp hw.2
        have h1 := hf₂_chart (chart.Φ w) ⟨hwΦW, hwΦO⟩
        rw [chart.left_inv w hw.1] at h1
        simpa [Lbar_n_chart, hwΦW] using h1
      have hcontOn : ContinuousOn (fun w =>
          ∑ μ : Fin (2 * n),
            conj (ellCoeff chart S.normalIdx μ (chart.Φ w)) * partialChart μ aC (chart.Φ w)) chart.W := by
        refine continuousOn_finsetSum _ fun μ _ => ?_
        have h1 : ContinuousOn (fun y => conj (ellCoeff chart S.normalIdx μ y)) (chart.Φ '' chart.W) :=
          Complex.conjCLE.continuous.comp_continuousOn (contDiffOn_ellCoeff chart S.normalIdx μ).continuousOn
        have h2 : ContinuousOn (partialChart μ aC) (chart.Φ '' chart.W) :=
          ((contDiff_infty_iff_fderiv.1 haC_sm).2.clm_apply
            (contDiff_const (c := chartBasisVec n μ))).continuous.continuousOn
        exact (h1.comp chart.smooth_Φ.continuousOn chart.mapsTo_Φ).mul
          (h2.comp chart.smooth_Φ.continuousOn chart.mapsTo_Φ)
      have hcontF : ContinuousAt (fun w =>
          ∑ μ : Fin (2 * n),
            conj (ellCoeff chart S.normalIdx μ (chart.Φ w)) * partialChart μ aC (chart.Φ w)) z :=
        hcontOn.continuousAt (chart.isOpen_W.mem_nhds hzW)
      exact (hcontF.congr hev.symm).continuousWithinAt
    · have hzK : z ∉ K := fun hz => hzW (chart.V_sub_W (hKV hz))
      have hev : f₂ =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with w hw
        have heva : aAmb =ᶠ[𝓝 w] 0 := by
          filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hw] with u hu
          exact hvan u hu
        simp [f₂, VField.applyBar_def, dzbar, dzbarDir, heva.fderiv_eq]
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
  have hF₂_cont_K : ContinuousOn (fun w =>
      ∑ μ : Fin (2 * n),
        conj (ellCoeff chart S.normalIdx μ (chart.Φ w)) * partialChart μ aC (chart.Φ w)) K := by
    refine continuousOn_finsetSum _ fun μ _ => ?_
    have hΦK : ContinuousOn chart.Φ K := chart.smooth_Φ.continuousOn.mono (hKV.trans chart.V_sub_W)
    have h1 : ContinuousOn (fun y => conj (ellCoeff chart S.normalIdx μ y)) (chart.Φ '' K) :=
      (Complex.conjCLE.continuous.comp_continuousOn
        ((contDiffOn_ellCoeff chart S.normalIdx μ).continuousOn.mono
          (Set.image_mono (hKV.trans chart.V_sub_W))))
    have h2 : ContinuousOn (partialChart μ aC) (chart.Φ '' K) :=
      ((contDiff_infty_iff_fderiv.1 haC_sm).2.clm_apply
        (contDiff_const (c := chartBasisVec n μ))).continuous.continuousOn
    exact (h1.comp hΦK (Set.mapsTo_image chart.Φ K)).mul (h2.comp hΦK (Set.mapsTo_image chart.Φ K))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF₂_cont_K
  have hf₂_bd : ∀ z ∈ S.Ω, ‖f₂ z‖ ≤ max B 0 := by
    intro z hzΩ
    by_cases hzK : z ∈ K
    · have hzW : z ∈ chart.W := chart.V_sub_W (hKV hzK)
      have hyW : chart.Φ z ∈ chart.Φ '' chart.W := ⟨z, hzW, rfl⟩
      have hyO : chart.Φ z ∈ halfSpaceOpen (2 * n - 1) := by
        change (chart.Φ z).2 < 0
        rw [chart.last_eq_r z hzW]
        exact (S.isDef.mem_iff z).mp hzΩ
      have h1 := hf₂_chart (chart.Φ z) ⟨hyW, hyO⟩
      rw [chart.left_inv z hzW] at h1
      have h1' : f₂ z = ∑ μ : Fin (2 * n),
          conj (ellCoeff chart S.normalIdx μ (chart.Φ z)) * partialChart μ aC (chart.Φ z) := by
        simpa [Lbar_n_chart, hyW] using h1
      rw [h1']
      exact le_trans (hB z hzK) (le_max_left _ _)
    · have heva : aAmb =ᶠ[𝓝 z] 0 := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with u hu
        exact hvan u hu
      have hz0 : f₂ z = 0 := by simp [f₂, VField.applyBar_def, dzbar, dzbarDir, heva.fderiv_eq]
      rw [hz0, norm_zero]
      exact le_max_right _ _
  have _ : IsFiniteMeasure (S.dVg.restrict S.Ω) := drn_isFiniteMeasure_dVg S
  have hf₂_meas : AEStronglyMeasurable f₂ (S.dVg.restrict S.Ω) :=
    hf₂_cont.aestronglyMeasurable S.isOpen_Ω.measurableSet
  have hf₂_int : IntegrableOn (fun z => ‖f₂ z‖ ^ 2) S.Ω S.dVg := by
    refine Integrable.of_bound (hf₂_meas.norm.pow 2) ((max B 0) ^ 2) ?_
    filter_upwards [ae_restrict_mem S.isOpen_Ω.measurableSet] with z hzΩ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hf₂_bd z hzΩ) 2
  have hccm := drn_scalar_bound S chart hf₂_meas hf₂_int hsupp2
  set af₂ := Set.indicator (chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1))
    (chartIdentify chart f₂)
  obtain ⟨B_β, hB_β⟩ := hβ_sm.continuous.bounded_above_of_compact_support hβ_supp
  have hβ_bdd : BddAbove (Set.range fun y : ChartSpace n => ‖β y‖) :=
    ⟨B_β, by rintro _ ⟨y, rfl⟩; exact hB_β y⟩
  have hβ_le : ∀ y : ChartSpace n, ‖β y‖ ≤ M_β := fun y => le_csSup hβ_bdd ⟨y, rfl⟩
  have hflat_le : flatNormSqENN g₂ ≤ ENNReal.ofReal (M_β ^ 2) * flatNormSqENN af₂ := by
    unfold flatNormSqENN
    rw [← setLIntegral_congr (drn_halfSpaceOpen_ae_eq_closed (2 * n - 1)),
      ← setLIntegral_congr (drn_halfSpaceOpen_ae_eq_closed (2 * n - 1)),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (isOpen_halfSpaceOpen (2 * n - 1)).measurableSet] with y hyO
    by_cases hyW : y ∈ chart.Φ '' chart.W
    · have h2 : g₂ y = β y * af₂ y := by
        dsimp only [g₂, af₂]
        rw [Set.indicator_of_mem (show y ∈ chart.Φ '' chart.W ∩ halfSpaceClosed (2 * n - 1) from
          ⟨hyW, halfSpaceOpen_subset_closed _ hyO⟩),
          chartIdentify_apply, hf₂_chart y ⟨hyW, hyO⟩]
      rw [h2, norm_mul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr
      exact hβ_le y
    · have hβ0 : β y = 0 := image_eq_zero_of_notMem_tsupport fun h => hyW (hβ_tsupp h)
      simp [g₂, hβ0]
  have hκ_pos : 0 < kappaMin S chart := kappaMin_pos S chart
  have hflat_af₂ : flatNormSqENN af₂ ≤
      ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq f₂) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)]
    calc flatNormSqENN af₂
        = ENNReal.ofReal (kappaMin S chart)⁻¹ *
            (ENNReal.ofReal (kappaMin S chart) * flatNormSqENN af₂) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le),
            inv_mul_cancel₀ hκ_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (kappaMin S chart)⁻¹ * ENNReal.ofReal (S.scalarNormSq f₂) := by
          gcongr
  have hS_nn : 0 ≤ S.scalarNormSq f₂ := drn_scalarNormSq_nonneg S f₂
  have hconst_eq : ENNReal.ofReal (M_β ^ 2) * ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq f₂) =
      ENNReal.ofReal
        ((M_β * (Real.sqrt (kappaMin S chart))⁻¹ * Real.sqrt (S.scalarNormSq f₂)) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg M_β)]
    congr 1
    rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt hS_nn]
    ring
  calc tanNormSqENN (-1) (fun y => β y * Lbar_n_chart a y)
      = tanNormSqENN (-1) g₂ := htan_eq
    _ ≤ flatNormSqENN g₂ := hstep_mono
    _ ≤ ENNReal.ofReal (M_β ^ 2) * flatNormSqENN af₂ := hflat_le
    _ ≤ ENNReal.ofReal (M_β ^ 2) * ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq f₂) := by
        gcongr
    _ = _ := hconst_eq

/-- Blueprint Step 3: `‖β_α ∂_α a‖_{-1, tan} ≤ (2π)^{-d/2} 2^{1/2} K̄_1(β_α) κ_min^{-1/2} ‖a‖`. -/
private lemma drn_step3_bound {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {ψ : ChartSpace n → ℂ} (hψ_sm : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    (α : Fin (2 * n - 1))
    {a : ChartSpace n → ℂ} (ha : a ∈ ClassC (2 * n - 1))
    {K : Set (Cn n)} (hK : IsCompact K) (hKV : K ⊆ chart.V)
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0) :
    let aAmb : Cn n → ℂ := open Classical in
      fun z => if z ∈ chart.W ∩ closure S.Ω then a (chart.Φ z) else 0
    let Kbar : ℝ := sSup (Set.range fun r : ℝ =>
      ∫ ζ : TangentialSpace (2 * n - 1),
        japaneseBracket ζ ^ (1 : ℝ) * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖)
    tanNormSqENN (-1) (fun y => ψ y * partialTangential α a y) ≤
      ENNReal.ofReal
        ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar *
          (Real.sqrt (kappaMin S chart))⁻¹ * Real.sqrt (S.scalarNormSq aAmb)) ^ 2) := by
  intro aAmb Kbar
  obtain ⟨aC, haC_sm, haC_supp, haC_eq⟩ := drn_exists_compact_ext S chart ha hKV ha_supp
  have hslice_sm : ∀ (G : ChartSpace n → ℂ), ContDiff ℝ ∞ G →
      ∀ r : ℝ, ContDiff ℝ ∞ (fun x : TangentialSpace (2 * n - 1) => G (x, r)) := fun G hG r =>
    hG.comp (contDiff_id.prodMk contDiff_const)
  have hslice_supp : ∀ (G : ChartSpace n → ℂ), HasCompactSupport G →
      ∀ r : ℝ, HasCompactSupport (fun x : TangentialSpace (2 * n - 1) => G (x, r)) := fun G hG r =>
    HasCompactSupport.intro (hG.isCompact.image continuous_fst) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, r), h, rfl⟩
  have hψ_r_sm := hslice_sm ψ hψ_sm
  have hψ_r_supp := hslice_supp ψ hψ_supp
  have haC_r_sm := hslice_sm aC haC_sm
  have haC_r_supp := hslice_supp aC haC_supp
  have ha_open : ∀ y ∈ halfSpaceOpen (2 * n - 1), a =ᶠ[𝓝 y] aC := by
    intro y hy
    filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy] with w hw
    exact (haC_eq (halfSpaceOpen_subset_closed _ hw)).symm
  have hfdu_slice : ∀ (r : ℝ) (x : TangentialSpace (2 * n - 1)),
      fderiv ℝ (fun x' => aC (x', r)) x (EuclideanSpace.single α 1) =
        partialTangential α aC (x, r) := by
    intro r x
    have h : HasFDerivAt (fun x' : TangentialSpace (2 * n - 1) => (x', r))
        ((ContinuousLinearMap.id ℝ (TangentialSpace (2 * n - 1))).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
    have h2 := ((haC_sm.differentiable (by simp) (x, r)).hasFDerivAt.comp x h).fderiv
    rw [show (fun x' => aC (x', r)) = aC ∘ (fun x' : TangentialSpace (2 * n - 1) => (x', r)) from rfl, h2]
    rfl
  have hdecay := fourierDecayUniform hψ_sm hψ_supp (M := 1) zero_le_one
  have hslice_bd : ∀ r : ℝ, r < 0 →
      sobolevNormSqFn (-1) (fun x => ψ (x, r) * partialTangential α a (x, r)) ≤
        ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
          ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖aC (x, r)‖ ^ 2) := by
    intro r hr
    set a_r_S : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      (haC_r_supp r).toSchwartzMap (haC_r_sm r)
    set da_r_S : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      LineDeriv.lineDerivOp (EuclideanSpace.single α (1 : ℝ)) a_r_S
    have hda_eq : ∀ x : TangentialSpace (2 * n - 1), partialTangential α a (x, r) = da_r_S x := by
      intro x
      have hfd : fderiv ℝ a (x, r) = fderiv ℝ aC (x, r) := (ha_open (x, r) hr).fderiv_eq
      rw [partialTangential, hfd, ← partialTangential, ← hfdu_slice r x]
      exact (SchwartzMap.lineDerivOp_apply_eq_fderiv (EuclideanSpace.single α (1 : ℝ)) a_r_S x).symm
    set F_r : TangentialSpace (2 * n - 1) → ℂ :=
      fun x => ψ (x, r) * partialTangential α a (x, r)
    have hF_r_eq : F_r = fun x => ψ (x, r) * da_r_S x := by
      funext x; simp [F_r, hda_eq x]
    have hF_r_sm : ContDiff ℝ ∞ F_r := by
      rw [hF_r_eq]; exact (hψ_r_sm r).mul (da_r_S.smooth ⊤)
    have hF_r_supp : HasCompactSupport F_r := by
      rw [hF_r_eq]
      exact HasCompactSupport.of_support_subset_isCompact (hψ_r_supp r).isCompact fun x hx =>
        subset_tsupport _ fun h0 => hx (by simp [h0])
    have hF_r_mem : MemLp F_r 2 volume := (hF_r_supp.toSchwartzMap hF_r_sm).memLp 2 volume
    have hmul_eq : hF_r_mem.toLp F_r = mulL2 (fun x => ψ (x, r)) (da_r_S.toLp 2 volume) := by
      refine Lp.ext ?_
      filter_upwards [hF_r_mem.coeFn_toLp,
        Catlin.Cited.mulL2_compactSupport_ae (hψ_r_sm r) (hψ_r_supp r) (da_r_S.toLp 2 volume),
        da_r_S.coeFn_toLp 2 volume] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3, hF_r_eq]
    have hfn_l2 : sobolevNormSqFn (-1) F_r =
        sobolevNormSqL2 (-1) (mulL2 (fun x => ψ (x, r)) (da_r_S.toLp 2 volume)) := by
      classical
      simp only [sobolevNormSqFn, hF_r_mem, ↓reduceDIte, hmul_eq]
    have hfc := (fourierCommutator (hψ_r_sm r) (hψ_r_supp r) (da_r_S.toLp 2 volume)).2.2 (-1)
    have hint_le : ∫ ζ : TangentialSpace (2 * n - 1),
        japaneseBracket ζ ^ |(-1 : ℝ)| * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖ ≤ Kbar := by
      rw [show |(-1 : ℝ)| = (1 : ℝ) by norm_num]
      exact le_csSup hdecay.2 ⟨r, rfl⟩
    have hint_nn : 0 ≤ ∫ ζ : TangentialSpace (2 * n - 1),
        japaneseBracket ζ ^ |(-1 : ℝ)| * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖ :=
      integral_nonneg fun ζ => mul_nonneg
        (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) _).le (norm_nonneg _)
    have hconst_le : ENNReal.ofReal
        ((fourierScale (2 * n - 1) * (2 : ℝ) ^ (|(-1 : ℝ)| / 2) *
          ∫ ζ : TangentialSpace (2 * n - 1),
            japaneseBracket ζ ^ |(-1 : ℝ)| * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) ^ 2) ≤
        ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) := by
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ?_ ?_ 2)
      · exact mul_nonneg (mul_nonneg (fourierScale_pos _).le (Real.rpow_nonneg (by norm_num) _))
          hint_nn
      · rw [show |(-1 : ℝ)| = (1 : ℝ) by norm_num] at hint_le ⊢
        exact mul_le_mul_of_nonneg_left hint_le
          (mul_nonneg (fourierScale_pos _).le (Real.rpow_nonneg (by norm_num) _))
    have hda_le : sobolevNormSqL2 (-1) (da_r_S.toLp 2 volume) ≤
        sobolevNormSqL2 0 (a_r_S.toLp 2 volume) := by
      unfold sobolevNormSqL2
      refine lintegral_mono_ae ?_
      have hae1 : (fourier (2 * n - 1) (da_r_S.toLp 2 volume) :
            TangentialSpace (2 * n - 1) → ℂ) =ᵐ[volume]
          ⇑(fourierSchwartz (2 * n - 1) da_r_S) := by
        rw [toLp_fourierSchwartz]
        exact SchwartzMap.coeFn_toLp _ 2 volume
      have hae2 : (fourier (2 * n - 1) (a_r_S.toLp 2 volume) :
            TangentialSpace (2 * n - 1) → ℂ) =ᵐ[volume]
          ⇑(fourierSchwartz (2 * n - 1) a_r_S) := by
        rw [toLp_fourierSchwartz]
        exact SchwartzMap.coeFn_toLp _ 2 volume
      filter_upwards [hae1, hae2] with ξ hξ1 hξ2
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hξ1, hξ2, Catlin.Cited.fourierL2_deriv_schwartz a_r_S α ξ, norm_mul, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hjb_pos := japaneseBracket_pos ξ
      have habs_le : |ξ α| ≤ japaneseBracket ξ :=
        le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ξ α)
          (norm_le_japaneseBracket ξ)
      have hsq_le : |ξ α| ^ 2 ≤ japaneseBracket ξ ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) habs_le 2
      calc japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
              (|ξ α| ^ 2 * ‖fourierSchwartz (2 * n - 1) a_r_S ξ‖ ^ 2)
          ≤ japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
              (japaneseBracket ξ ^ 2 * ‖fourierSchwartz (2 * n - 1) a_r_S ξ‖ ^ 2) := by
            gcongr
        _ = (japaneseBracket ξ ^ (2 * (-1 : ℝ)) * japaneseBracket ξ ^ 2) *
              ‖fourierSchwartz (2 * n - 1) a_r_S ξ‖ ^ 2 := by ring
        _ = japaneseBracket ξ ^ (2 * (0 : ℝ)) * ‖fourierSchwartz (2 * n - 1) a_r_S ξ‖ ^ 2 := by
            rw [show (2 * (-1 : ℝ)) = (-2 : ℝ) by norm_num, Real.rpow_neg hjb_pos.le,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
              inv_mul_cancel₀ (pow_ne_zero 2 hjb_pos.ne'), mul_zero, Real.rpow_zero]
    have ha_l2_eq : sobolevNormSqL2 0 (a_r_S.toLp 2 volume) =
        ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖aC (x, r)‖ ^ 2) :=
      drn_sobolev_zero_eq (((haC_r_supp r).toSchwartzMap (haC_r_sm r)).memLp 2 volume)
    calc sobolevNormSqFn (-1) F_r
        = sobolevNormSqL2 (-1) (mulL2 (fun x => ψ (x, r)) (da_r_S.toLp 2 volume)) := hfn_l2
      _ ≤ ENNReal.ofReal
            ((fourierScale (2 * n - 1) * (2 : ℝ) ^ (|(-1 : ℝ)| / 2) *
              ∫ ζ : TangentialSpace (2 * n - 1),
                japaneseBracket ζ ^ |(-1 : ℝ)| *
                  ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) ^ 2) *
            sobolevNormSqL2 (-1) (da_r_S.toLp 2 volume) := hfc
      _ ≤ ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
            sobolevNormSqL2 0 (a_r_S.toLp 2 volume) := mul_le_mul' hconst_le hda_le
      _ = _ := by rw [ha_l2_eq]
  have htan_le_flat : tanNormSqENN (-1) (fun y => ψ y * partialTangential α a y) ≤
      ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
        flatNormSqENN a := by
    have hflat_aC : flatNormSqENN a = flatNormSqENN aC := by
      unfold flatNormSqENN
      refine setLIntegral_congr_fun (isClosed_halfSpaceClosed (2 * n - 1)).measurableSet
        fun y hyH => ?_
      rw [haC_eq hyH]
    have hflat_slice :
        (∫⁻ r in Set.Iio (0 : ℝ),
          ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖aC (x, r)‖ ^ 2)) =
        flatNormSqENN aC := by
      rw [setLIntegral_congr Iio_ae_eq_Iic, ← drn_tanNormSqENN_zero_eq_flat haC_sm haC_supp]
      unfold tanNormSqENN
      refine setLIntegral_congr_fun measurableSet_Iic fun r _ => ?_
      classical
      have hm : MemLp (fun x : TangentialSpace (2 * n - 1) => aC (x, r)) 2 volume :=
        ((haC_r_supp r).toSchwartzMap (haC_r_sm r)).memLp 2 volume
      simp only [sobolevNormSqFn, hm, ↓reduceDIte]
      exact (drn_sobolev_zero_eq hm).symm
    unfold tanNormSqENN
    rw [← setLIntegral_congr Iio_ae_eq_Iic]
    calc ∫⁻ r in Set.Iio (0 : ℝ), sobolevNormSqFn (-1) (fun x => ψ (x, r) * partialTangential α a (x, r))
        ≤ ∫⁻ r in Set.Iio (0 : ℝ),
            ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
              ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖aC (x, r)‖ ^ 2) :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Iio fun r hr => hslice_bd r hr)
      _ = ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
            ∫⁻ r in Set.Iio (0 : ℝ),
              ∫⁻ x : TangentialSpace (2 * n - 1), ENNReal.ofReal (‖aC (x, r)‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
            flatNormSqENN a := by
          rw [hflat_slice, hflat_aC]
  have hκ_pos : 0 < kappaMin S chart := kappaMin_pos S chart
  have hflat_le : flatNormSqENN a ≤ ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq aAmb) := by
    rw [ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le)]
    calc flatNormSqENN a
        = ENNReal.ofReal (kappaMin S chart)⁻¹ *
            (ENNReal.ofReal (kappaMin S chart) * flatNormSqENN a) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hκ_pos.le),
            inv_mul_cancel₀ hκ_pos.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (kappaMin S chart)⁻¹ * ENNReal.ofReal (S.scalarNormSq aAmb) := by
          have := drn_flatNormSq_le_scalarNormSq_aAmb S chart ha hK hKV ha_supp
          gcongr
  have hS_nn : 0 ≤ S.scalarNormSq aAmb := drn_scalarNormSq_nonneg S aAmb
  have hconst_eq : ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
        ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq aAmb) =
      ENNReal.ofReal
        ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar *
          (Real.sqrt (kappaMin S chart))⁻¹ * Real.sqrt (S.scalarNormSq aAmb)) ^ 2) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    rw [mul_pow, mul_pow, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hκ_pos.le, Real.sq_sqrt hS_nn]
    ring
  calc tanNormSqENN (-1) (fun y => ψ y * partialTangential α a y)
      ≤ ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
          flatNormSqENN a := htan_le_flat
    _ ≤ ENNReal.ofReal ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar) ^ 2) *
          ENNReal.ofReal ((kappaMin S chart)⁻¹ * S.scalarNormSq aAmb) := by gcongr
    _ = _ := hconst_eq

/-- Continuity of the slice Fourier integral `(r, ξ) ↦ fourierIntegralRd (G(·, r)) ξ`
and measurability of `r ↦ sobolevNormSqFn (-1) (G(·, r))` for `G ∈ C_c^∞(ℝ^{d+1})`. -/
private lemma drn_sobolev_neg1_slice_eq_and_measurable {d : ℕ}
    {G : TangentialSpace d × ℝ → ℂ} (hG_sm : ContDiff ℝ ∞ G) (hG_supp : HasCompactSupport G) :
    (∀ r : ℝ, sobolevNormSqFn (-1) (fun x => G (x, r)) =
      ∫⁻ ξ : TangentialSpace d,
        ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖fourierIntegralRd (fun x => G (x, r)) ξ‖ ^ 2)) ∧
    Measurable (fun r : ℝ => sobolevNormSqFn (-1) (fun x => G (x, r))) := by
  have hslice_sm : ∀ r : ℝ, ContDiff ℝ ∞ (fun x : TangentialSpace d => G (x, r)) := fun r =>
    hG_sm.comp (contDiff_id.prodMk contDiff_const)
  have hslice_supp : ∀ r : ℝ, HasCompactSupport (fun x : TangentialSpace d => G (x, r)) := fun r =>
    HasCompactSupport.intro (hG_supp.isCompact.image continuous_fst) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, r), h, rfl⟩
  have heq : ∀ r : ℝ, sobolevNormSqFn (-1) (fun x => G (x, r)) =
      ∫⁻ ξ : TangentialSpace d,
        ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖fourierIntegralRd (fun x => G (x, r)) ξ‖ ^ 2) := by
    intro r
    set Gs : SchwartzMap (TangentialSpace d) ℂ :=
      (hslice_supp r).toSchwartzMap (hslice_sm r)
    have hmem : MemLp (fun x => G (x, r)) 2 volume := Gs.memLp 2 volume
    classical
    simp only [sobolevNormSqFn, hmem, ↓reduceDIte]
    unfold sobolevNormSqL2
    have hcoe : (fourier d (hmem.toLp (fun x => G (x, r))) : TangentialSpace d → ℂ) =ᵐ[volume]
        fun ξ => fourierIntegralRd (fun x => G (x, r)) ξ := by
      have h1 : hmem.toLp (fun x => G (x, r)) = Gs.toLp 2 volume := by
        refine Lp.ext ?_
        exact hmem.coeFn_toLp.trans (Gs.coeFn_toLp 2 volume).symm
      rw [h1, toLp_fourierSchwartz]
      filter_upwards [SchwartzMap.coeFn_toLp (fourierSchwartz d Gs) 2 volume] with ξ hξ
      rw [hξ, fourierSchwartz_apply_eq_integral]
      rfl
    refine lintegral_congr_ae ?_
    filter_upwards [hcoe] with ξ hξ
    rw [hξ]
  have hcont_int : Continuous (fun p : ℝ × TangentialSpace d =>
      fourierIntegralRd (fun x => G (x, p.1)) p.2) := by
    set K₁ : Set (TangentialSpace d) := Prod.fst '' tsupport G
    have hK₁ : IsCompact K₁ := hG_supp.isCompact.image continuous_fst
    obtain ⟨B, hB⟩ := hG_sm.continuous.bounded_above_of_compact_support hG_supp
    set bound : TangentialSpace d → ℝ := K₁.indicator fun _ => B
    have hbd_int : Integrable bound volume := by
      rw [integrable_indicator_iff hK₁.measurableSet]
      exact continuousOn_const.integrableOn_compact hK₁
    have hker_cont : ∀ x : TangentialSpace d, Continuous (fun p : ℝ × TangentialSpace d =>
        Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * G (x, p.1)) := by
      intro x
      have h1 : Continuous (fun p : ℝ × TangentialSpace d =>
          Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ))) :=
        Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp
            ((continuous_const.inner continuous_id).comp continuous_snd)))
      have h2 : Continuous (fun p : ℝ × TangentialSpace d => G (x, p.1)) :=
        hG_sm.continuous.comp (continuous_const.prodMk continuous_fst)
      exact h1.mul h2
    have hcont_bochner : Continuous (fun p : ℝ × TangentialSpace d =>
        ∫ x : TangentialSpace d, Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ)) * G (x, p.1)) := by
      refine continuous_of_dominated
        (fun p => ((Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)))).mul
          (hslice_sm p.1).continuous).aestronglyMeasurable)
        (fun p => ae_of_all _ fun x => ?_) hbd_int (ae_of_all _ hker_cont)
      have hexp_norm : ‖Complex.exp (-Complex.I * (inner ℝ x p.2 : ℂ))‖ = 1 := by
        rw [show (-Complex.I * (inner ℝ x p.2 : ℂ)) = ((-inner ℝ x p.2 : ℝ) : ℂ) * Complex.I by
          push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [norm_mul, hexp_norm, one_mul]
      dsimp only [bound]
      by_cases hx : x ∈ K₁
      · rw [Set.indicator_of_mem hx]; exact hB (x, p.1)
      · have h0 : G (x, p.1) = 0 := image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, p.1), h, rfl⟩
        rw [Set.indicator_of_notMem hx, h0, norm_zero]
    exact continuous_const.mul hcont_bochner
  have hjb_cont : Continuous (japaneseBracket : TangentialSpace d → ℝ) :=
    (continuous_const.add (continuous_norm.pow 2)).sqrt
  have hjoint_meas : Measurable (fun p : ℝ × TangentialSpace d =>
      ENNReal.ofReal (japaneseBracket p.2 ^ (2 * (-1 : ℝ)) *
        ‖fourierIntegralRd (fun x => G (x, p.1)) p.2‖ ^ 2)) := by
    refine Continuous.measurable ?_
    refine ENNReal.continuous_ofReal.comp ?_
    refine ((hjb_cont.comp continuous_snd).rpow_const ?_).mul (hcont_int.norm.pow 2)
    intro p
    exact Or.inl (japaneseBracket_pos p.2).ne'
  refine ⟨heq, ?_⟩
  rw [show (fun r : ℝ => sobolevNormSqFn (-1) (fun x => G (x, r))) =
      fun r : ℝ => ∫⁻ ξ : TangentialSpace d,
        ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖fourierIntegralRd (fun x => G (x, r)) ξ‖ ^ 2) from funext heq]
  exact hjoint_meas.lintegral_prod_right'

/-- Slicewise `H^{-1}` triangle inequality for `C_c^∞` functions `G₀ - ∑ α, Gα`. -/
private lemma drn_sobolev_neg1_sub_sum_le {n : ℕ} (hn : 1 ≤ n)
    {G₀ : ChartSpace n → ℂ} (hG₀_sm : ContDiff ℝ ∞ G₀) (hG₀_supp : HasCompactSupport G₀)
    {Gα : Fin (2 * n - 1) → ChartSpace n → ℂ}
    (hGα_sm : ∀ α, ContDiff ℝ ∞ (Gα α)) (hGα_supp : ∀ α, HasCompactSupport (Gα α))
    {Gpn : ChartSpace n → ℂ} (hGpn_sm : ContDiff ℝ ∞ Gpn) (hGpn_supp : HasCompactSupport Gpn)
    (hGpn_eq : ∀ y, Gpn y = G₀ y - ∑ α : Fin (2 * n - 1), Gα α y) (r : ℝ) :
    sobolevNormSqFn (-1) (fun x => Gpn (x, r)) ≤
      ENNReal.ofReal (2 * (n : ℝ)) *
        (sobolevNormSqFn (-1) (fun x => G₀ (x, r)) +
          ∑ α : Fin (2 * n - 1), sobolevNormSqFn (-1) (fun x => Gα α (x, r))) := by
  have hs0 := drn_sobolev_neg1_slice_eq_and_measurable hG₀_sm hG₀_supp
  have hsα : ∀ α : Fin (2 * n - 1),
      (∀ r' : ℝ, sobolevNormSqFn (-1) (fun x => Gα α (x, r')) =
        ∫⁻ ξ : TangentialSpace (2 * n - 1),
          ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
            ‖fourierIntegralRd (fun x => Gα α (x, r')) ξ‖ ^ 2)) :=
    fun α => (drn_sobolev_neg1_slice_eq_and_measurable (hGα_sm α) (hGα_supp α)).1
  have hspn := drn_sobolev_neg1_slice_eq_and_measurable hGpn_sm hGpn_supp
  rw [hspn.1 r, hs0.1 r]
  have hsum_rw : (∑ α : Fin (2 * n - 1), sobolevNormSqFn (-1) (fun x => Gα α (x, r))) =
      ∑ α : Fin (2 * n - 1), ∫⁻ ξ : TangentialSpace (2 * n - 1),
        ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2) :=
    Finset.sum_congr rfl fun α _ => hsα α r
  rw [hsum_rw]
  have hslice_sm : ∀ (G : ChartSpace n → ℂ), ContDiff ℝ ∞ G →
      ContDiff ℝ ∞ (fun x : TangentialSpace (2 * n - 1) => G (x, r)) := fun G hG =>
    hG.comp (contDiff_id.prodMk contDiff_const)
  have hslice_supp : ∀ (G : ChartSpace n → ℂ), HasCompactSupport G →
      HasCompactSupport (fun x : TangentialSpace (2 * n - 1) => G (x, r)) := fun G hG =>
    HasCompactSupport.intro (hG.isCompact.image continuous_fst) fun x hx =>
      image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, r), h, rfl⟩
  have hfour_lin : ∀ ξ : TangentialSpace (2 * n - 1),
      fourierIntegralRd (fun x => Gpn (x, r)) ξ =
        fourierIntegralRd (fun x => G₀ (x, r)) ξ -
          ∑ α : Fin (2 * n - 1), fourierIntegralRd (fun x => Gα α (x, r)) ξ := by
    intro ξ
    have hint0 : Integrable (fun x : TangentialSpace (2 * n - 1) =>
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * G₀ (x, r)) volume :=
      ((Continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))
        (hslice_sm G₀ hG₀_sm).continuous).integrable_of_hasCompactSupport
        (hslice_supp G₀ hG₀_supp).mul_left)
    have hintα : ∀ α : Fin (2 * n - 1), Integrable (fun x : TangentialSpace (2 * n - 1) =>
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * Gα α (x, r)) volume := fun α =>
      ((Continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_id.inner continuous_const))))
        (hslice_sm (Gα α) (hGα_sm α)).continuous).integrable_of_hasCompactSupport
        (hslice_supp (Gα α) (hGα_supp α)).mul_left)
    have hintsum : Integrable (fun x : TangentialSpace (2 * n - 1) =>
        ∑ α : Fin (2 * n - 1),
          Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * Gα α (x, r)) volume :=
      integrable_finsetSum _ fun α _ => hintα α
    unfold fourierIntegralRd
    have hker : (fun x : TangentialSpace (2 * n - 1) =>
        Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * Gpn (x, r)) =
        fun x => Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * G₀ (x, r) -
          ∑ α : Fin (2 * n - 1),
            Complex.exp (-Complex.I * (inner ℝ x ξ : ℂ)) * Gα α (x, r) := by
      funext x
      rw [hGpn_eq (x, r), mul_sub, Finset.mul_sum]
    rw [hker, integral_sub hint0 hintsum, integral_finsetSum _ fun α _ => hintα α,
      mul_sub, Finset.mul_sum]
  have hpt_ξ : ∀ ξ : TangentialSpace (2 * n - 1),
      ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
        ‖fourierIntegralRd (fun x => Gpn (x, r)) ξ‖ ^ 2) ≤
      ENNReal.ofReal (2 * (n : ℝ)) *
        (ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2) +
          ∑ α : Fin (2 * n - 1), ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
            ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2)) := by
    intro ξ
    let fOpt : Option (Fin (2 * n - 1)) → ℝ := fun u =>
      Option.elim u ‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖
        (fun α => ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖)
    have htri : ‖fourierIntegralRd (fun x => Gpn (x, r)) ξ‖ ≤
        ∑ u : Option (Fin (2 * n - 1)), fOpt u := by
      rw [hfour_lin ξ, Fintype.sum_option]
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have hsq_tri : ‖fourierIntegralRd (fun x => Gpn (x, r)) ξ‖ ^ 2 ≤
        (2 * (n : ℝ)) *
          (‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2 +
            ∑ α : Fin (2 * n - 1), ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2) := by
      have h1 : ‖fourierIntegralRd (fun x => Gpn (x, r)) ξ‖ ^ 2 ≤
          (∑ u : Option (Fin (2 * n - 1)), fOpt u) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Fin (2 * n - 1)))))
        (f := fOpt)
      have hcard : ((Finset.univ : Finset (Option (Fin (2 * n - 1)))).card : ℝ) = 2 * (n : ℝ) := by
        rw [Finset.card_univ, Fintype.card_option, Fintype.card_fin]
        have hdn : (2 * n - 1) + 1 = 2 * n := by omega
        exact_mod_cast hdn
      have hsum_sq : ∑ u : Option (Fin (2 * n - 1)), fOpt u ^ 2 =
          ‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2 +
            ∑ α : Fin (2 * n - 1), ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2 := by
        rw [Fintype.sum_option]
        rfl
      rw [hcard, hsum_sq] at h2
      exact h1.trans h2
    have hjb_nn : 0 ≤ japaneseBracket ξ ^ (2 * (-1 : ℝ)) :=
      (Real.rpow_pos_of_pos (japaneseBracket_pos ξ) _).le
    have h2n_nn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    have hrhs_real : japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖fourierIntegralRd (fun x => Gpn (x, r)) ξ‖ ^ 2 ≤
        (2 * (n : ℝ)) *
          (japaneseBracket ξ ^ (2 * (-1 : ℝ)) * ‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2 +
            ∑ α : Fin (2 * n - 1), japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
              ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2) := by
      calc japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
            ‖fourierIntegralRd (fun x => Gpn (x, r)) ξ‖ ^ 2
          ≤ japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
              ((2 * (n : ℝ)) *
                (‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2 +
                  ∑ α : Fin (2 * n - 1), ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq_tri hjb_nn
        _ = (2 * (n : ℝ)) *
              (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
                (‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2 +
                  ∑ α : Fin (2 * n - 1), ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2)) := by
            ring
        _ = _ := by
            rw [mul_add, Finset.mul_sum]
    refine (ENNReal.ofReal_le_ofReal hrhs_real).trans ?_
    rw [ENNReal.ofReal_mul h2n_nn, ENNReal.ofReal_add (by positivity)
      (Finset.sum_nonneg fun α _ => by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun α _ => by positivity)]
  have hm0 : Measurable (fun ξ : TangentialSpace (2 * n - 1) =>
      ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
        ‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2)) := by
    refine Continuous.measurable (ENNReal.continuous_ofReal.comp ?_)
    have hjb : Continuous (japaneseBracket : TangentialSpace (2 * n - 1) → ℝ) :=
      (continuous_const.add (continuous_norm.pow 2)).sqrt
    let Gs : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      (hslice_supp G₀ hG₀_supp).toSchwartzMap (hslice_sm G₀ hG₀_sm)
    have hf : Continuous (fourierIntegralRd (fun x => G₀ (x, r))) := by
      have : fourierIntegralRd (fun x => G₀ (x, r)) = ⇑(fourierSchwartz (2 * n - 1) Gs) := by
        funext ξ; exact (fourierSchwartz_apply_eq_integral Gs ξ).symm
      rw [this]; exact SchwartzMap.continuous _
    exact (hjb.rpow_const fun ξ => Or.inl (japaneseBracket_pos ξ).ne').mul (hf.norm.pow 2)
  have hmα : ∀ α : Fin (2 * n - 1), Measurable (fun ξ : TangentialSpace (2 * n - 1) =>
      ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
        ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2)) := by
    intro α
    refine Continuous.measurable (ENNReal.continuous_ofReal.comp ?_)
    have hjb : Continuous (japaneseBracket : TangentialSpace (2 * n - 1) → ℝ) :=
      (continuous_const.add (continuous_norm.pow 2)).sqrt
    let Gs : SchwartzMap (TangentialSpace (2 * n - 1)) ℂ :=
      (hslice_supp (Gα α) (hGα_supp α)).toSchwartzMap (hslice_sm (Gα α) (hGα_sm α))
    have hf : Continuous (fourierIntegralRd (fun x => Gα α (x, r))) := by
      have : fourierIntegralRd (fun x => Gα α (x, r)) = ⇑(fourierSchwartz (2 * n - 1) Gs) := by
        funext ξ; exact (fourierSchwartz_apply_eq_integral Gs ξ).symm
      rw [this]; exact SchwartzMap.continuous _
    exact (hjb.rpow_const fun ξ => Or.inl (japaneseBracket_pos ξ).ne').mul (hf.norm.pow 2)
  calc ∫⁻ ξ : TangentialSpace (2 * n - 1),
        ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
          ‖fourierIntegralRd (fun x => Gpn (x, r)) ξ‖ ^ 2)
      ≤ ∫⁻ ξ : TangentialSpace (2 * n - 1),
          ENNReal.ofReal (2 * (n : ℝ)) *
            (ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
              ‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2) +
              ∑ α : Fin (2 * n - 1), ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
                ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2)) :=
        lintegral_mono hpt_ξ
    _ = ENNReal.ofReal (2 * (n : ℝ)) *
          ∫⁻ ξ : TangentialSpace (2 * n - 1),
            (ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
              ‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2) +
              ∑ α : Fin (2 * n - 1), ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
                ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2)) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * (n : ℝ)) *
          ((∫⁻ ξ : TangentialSpace (2 * n - 1),
              ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
                ‖fourierIntegralRd (fun x => G₀ (x, r)) ξ‖ ^ 2)) +
            ∑ α : Fin (2 * n - 1), ∫⁻ ξ : TangentialSpace (2 * n - 1),
              ENNReal.ofReal (japaneseBracket ξ ^ (2 * (-1 : ℝ)) *
                ‖fourierIntegralRd (fun x => Gα α (x, r)) ξ‖ ^ 2)) := by
        congr 1
        rw [lintegral_add_left hm0,
          lintegral_finsetSum _ fun α _ => hmα α]

/-- Triangle inequality in `tanNormSqENN (-1)` for `F₀ - ∑ α, F_α`. -/
private lemma drn_tanNorm_sub_sum_le {n : ℕ} (S : Setting n) {z₀ : Cn n}
    (chart : BoundaryChart S z₀)
    {β : ChartSpace n → ℂ} (hβ_sm : ContDiff ℝ ∞ β) (hβ_supp : HasCompactSupport β)
    (hβ_tsupp : tsupport β ⊆ chart.Φ '' chart.W)
    {β_α : Fin (2 * n - 1) → ChartSpace n → ℂ}
    (hβα_sm : ∀ α, ContDiff ℝ ∞ (β_α α)) (hβα_supp : ∀ α, HasCompactSupport (β_α α))
    {a : ChartSpace n → ℂ} (ha : a ∈ ClassC (2 * n - 1))
    {K : Set (Cn n)} (hKV : K ⊆ chart.V)
    (ha_supp : ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0)
    (hident : ∀ y ∈ halfSpaceClosed (2 * n - 1),
      partialNormal a y =
        β y * (open Classical in
          if y ∈ chart.Φ '' chart.W then
            ∑ μ : Fin (2 * n), conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y
          else 0) -
          ∑ α : Fin (2 * n - 1), β_α α y * partialTangential α a y) :
    tanNormSqENN (-1) (partialNormal a) ≤
      ENNReal.ofReal (2 * (n : ℝ)) *
        (tanNormSqENN (-1) (fun y =>
          β y * (open Classical in
            if y ∈ chart.Φ '' chart.W then
              ∑ μ : Fin (2 * n), conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y
            else 0)) +
          ∑ α : Fin (2 * n - 1), tanNormSqENN (-1) (fun y => β_α α y * partialTangential α a y)) := by
  obtain ⟨aC, haC_sm, -, haC_eq⟩ := drn_exists_compact_ext S chart ha hKV ha_supp
  set Lbar : (ChartSpace n → ℂ) → ChartSpace n → ℂ := fun b y =>
    open Classical in
    if y ∈ chart.Φ '' chart.W then
      ∑ μ : Fin (2 * n), conj (ellCoeff chart S.normalIdx μ y) * partialChart μ b y
    else 0
  set g₀ : ChartSpace n → ℂ := fun y => β y * Lbar aC y
  have hg₀_sm : ContDiff ℝ ∞ g₀ := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ tsupport β
    · have hyW : y ∈ chart.Φ '' chart.W := hβ_tsupp hy
      have hev : g₀ =ᶠ[𝓝 y] fun w =>
          β w * ∑ μ : Fin (2 * n), conj (ellCoeff chart S.normalIdx μ w) * partialChart μ aC w := by
        filter_upwards [chart.isOpen_image.mem_nhds hyW] with w hw
        simp [g₀, Lbar, hw]
      have hsum_sm : ContDiffOn ℝ ∞
          (fun w => ∑ μ : Fin (2 * n),
            conj (ellCoeff chart S.normalIdx μ w) * partialChart μ aC w)
          (chart.Φ '' chart.W) := by
        refine ContDiffOn.sum fun μ _ => ?_
        have h1 := Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_ellCoeff chart S.normalIdx μ)
        have h2 : ContDiff ℝ ∞ (partialChart μ aC) :=
          ((contDiff_infty_iff_fderiv.1 haC_sm).2.clm_apply (contDiff_const (c := chartBasisVec n μ)))
        exact h1.mul h2.contDiffOn
      exact (hβ_sm.contDiffAt.mul (hsum_sm.contDiffAt (chart.isOpen_image.mem_nhds hyW))).congr_of_eventuallyEq
        hev
    · have hev : g₀ =ᶠ[𝓝 y] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport β).isOpen_compl.mem_nhds hy] with w hw
        have h0 : β w = 0 := image_eq_zero_of_notMem_tsupport hw
        simp [g₀, h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg₀_supp : HasCompactSupport g₀ := by
    refine HasCompactSupport.of_support_subset_isCompact hβ_supp.isCompact fun y hy => ?_
    apply subset_tsupport
    intro h0
    apply hy
    simp [g₀, h0]
  set g_α : Fin (2 * n - 1) → ChartSpace n → ℂ := fun α y => β_α α y * partialTangential α aC y
  have hgα_sm : ∀ α : Fin (2 * n - 1), ContDiff ℝ ∞ (g_α α) := fun α =>
    (hβα_sm α).mul ((contDiff_infty_iff_fderiv.1 haC_sm).2.clm_apply
      (contDiff_const (c := tangentialUnit α)))
  have hgα_supp : ∀ α : Fin (2 * n - 1), HasCompactSupport (g_α α) := fun α => by
    refine HasCompactSupport.of_support_subset_isCompact (hβα_supp α).isCompact fun y hy => ?_
    apply subset_tsupport
    intro h0
    apply hy
    simp [g_α, h0]
  set g_pn : ChartSpace n → ℂ := fun y => g₀ y - ∑ α : Fin (2 * n - 1), g_α α y
  have hgpn_sm : ContDiff ℝ ∞ g_pn := hg₀_sm.sub (ContDiff.sum fun α _ => hgα_sm α)
  have hgpn_supp : HasCompactSupport g_pn := by
    have hsum : HasCompactSupport (fun y => ∑ α : Fin (2 * n - 1), g_α α y) := by
      refine Finset.induction_on (Finset.univ : Finset (Fin (2 * n - 1))) ?_ ?_
      · change HasCompactSupport (0 : ChartSpace n → ℂ)
        exact HasCompactSupport.zero
      · intro α s hα ih
        simp_rw [Finset.sum_insert hα]
        exact (hgα_supp α).add ih
    change HasCompactSupport (g₀ - fun y => ∑ α : Fin (2 * n - 1), g_α α y)
    exact hg₀_supp.sub hsum
  have ha_open : ∀ y ∈ halfSpaceOpen (2 * n - 1), a =ᶠ[𝓝 y] aC := by
    intro y hy
    filter_upwards [(isOpen_halfSpaceOpen (2 * n - 1)).mem_nhds hy] with w hw
    exact (haC_eq (halfSpaceOpen_subset_closed _ hw)).symm
  have hs0 := drn_sobolev_neg1_slice_eq_and_measurable hg₀_sm hg₀_supp
  have hsα := fun α : Fin (2 * n - 1) =>
    drn_sobolev_neg1_slice_eq_and_measurable (hgα_sm α) (hgα_supp α)
  have htan_eq_pn : tanNormSqENN (-1) (partialNormal a) = tanNormSqENN (-1) g_pn := by
    refine drn_tanNormSqENN_congr_halfSpaceOpen (-1) fun y hy => ?_
    have h1 := hident y (halfSpaceOpen_subset_closed _ hy)
    have hfd : fderiv ℝ a y = fderiv ℝ aC y := (ha_open y hy).fderiv_eq
    have hpc : ∀ μ : Fin (2 * n), partialChart μ a y = partialChart μ aC y :=
      fun μ => by simp [partialChart, hfd]
    have hpt : ∀ α : Fin (2 * n - 1), partialTangential α a y = partialTangential α aC y :=
      fun α => by simp [partialTangential, hfd]
    dsimp only [g_pn, g₀, g_α, Lbar]
    rw [h1]
    congr 1
    · congr 1
      by_cases hyW : y ∈ chart.Φ '' chart.W <;> simp [hyW, hpc]
    · exact Finset.sum_congr rfl fun α _ => by rw [hpt α]
  have htan_eq_0 : tanNormSqENN (-1) (fun y => β y * Lbar a y) = tanNormSqENN (-1) g₀ := by
    refine drn_tanNormSqENN_congr_halfSpaceOpen (-1) fun y hy => ?_
    have hfd : fderiv ℝ a y = fderiv ℝ aC y := (ha_open y hy).fderiv_eq
    have hpc : ∀ μ : Fin (2 * n), partialChart μ a y = partialChart μ aC y :=
      fun μ => by simp [partialChart, hfd]
    dsimp only [g₀, Lbar]
    congr 1
    by_cases hyW : y ∈ chart.Φ '' chart.W <;> simp [hyW, hpc]
  have htan_eq_α : ∀ α : Fin (2 * n - 1),
      tanNormSqENN (-1) (fun y => β_α α y * partialTangential α a y) = tanNormSqENN (-1) (g_α α) := by
    intro α
    refine drn_tanNormSqENN_congr_halfSpaceOpen (-1) fun y hy => ?_
    have hfd : fderiv ℝ a y = fderiv ℝ aC y := (ha_open y hy).fderiv_eq
    dsimp only [g_α]
    congr 1
    simp only [partialTangential, hfd]
  rw [htan_eq_pn, htan_eq_0]
  simp_rw [htan_eq_α]
  unfold tanNormSqENN
  calc ∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn (-1) (fun x => g_pn (x, r))
      ≤ ∫⁻ r in Set.Iic (0 : ℝ),
          ENNReal.ofReal (2 * (n : ℝ)) *
            (sobolevNormSqFn (-1) (fun x => g₀ (x, r)) +
              ∑ α : Fin (2 * n - 1), sobolevNormSqFn (-1) (fun x => g_α α (x, r))) :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Iic fun r _ =>
          drn_sobolev_neg1_sub_sum_le S.hn hg₀_sm hg₀_supp hgα_sm hgα_supp
            hgpn_sm hgpn_supp (fun y => rfl) r)
    _ = ENNReal.ofReal (2 * (n : ℝ)) *
          ∫⁻ r in Set.Iic (0 : ℝ),
            (sobolevNormSqFn (-1) (fun x => g₀ (x, r)) +
              ∑ α : Fin (2 * n - 1), sobolevNormSqFn (-1) (fun x => g_α α (x, r))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * (n : ℝ)) *
          ((∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn (-1) (fun x => g₀ (x, r))) +
            ∑ α : Fin (2 * n - 1),
              ∫⁻ r in Set.Iic (0 : ℝ), sobolevNormSqFn (-1) (fun x => g_α α (x, r))) := by
        congr 1
        rw [lintegral_add_left hs0.2,
          lintegral_finsetSum _ fun α _ => (hsα α).2]

end DrNegativeNormHelpers

/-- [pde:lem:dr-negative] Negative tangential Sobolev bound `‖∂_r a‖_{-1, tan} ≤ C_r (‖L̄_n a‖ + ‖a‖)` and half-space decomposition `∂_r a = β L̄_n a - ∑_α β_α ∂_α a` for `a ∈ 𝒞` supported in `V`. -/
theorem drNegativeNorm {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀) :
    (∃ C_r : ℝ, 0 < C_r ∧
      ∀ a ∈ ClassC (2 * n - 1),
        (∃ K : Set (Cn n), IsCompact K ∧ K ⊆ chart.V ∧
          ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0) →
        let aAmb : Cn n → ℂ := open Classical in
          fun z => if z ∈ chart.W ∩ closure S.Ω then a (chart.Φ z) else 0
        tanNormSqENN (-1) (partialNormal a) ≤
          ENNReal.ofReal
            ((C_r * (Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb)) +
              Real.sqrt (S.scalarNormSq aAmb))) ^ 2)) ∧
    (∀ {χ₀ : ChartSpace n → ℝ},
      ContDiff ℝ ∞ χ₀ → HasCompactSupport χ₀ →
      tsupport χ₀ ⊆ chart.Φ '' chart.W →
      (∀ y ∈ chart.Φ '' closure chart.V, χ₀ y = 1) →
      let β : ChartSpace n → ℂ := fun y =>
        (χ₀ y : ℂ) * ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ)
      let β_α : Fin (2 * n - 1) → ChartSpace n → ℂ := fun α y =>
        (χ₀ y : ℂ) * ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ) *
          conj (ellCoeff chart S.normalIdx
            ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ y)
      let Lbar_n_chart : (ChartSpace n → ℂ) → ChartSpace n → ℂ := fun a y =>
        open Classical in
        if y ∈ chart.Φ '' chart.W then
          ∑ μ : Fin (2 * n),
            conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y
        else 0
      (ContDiff ℝ ∞ β ∧ HasCompactSupport β) ∧
      (∀ α : Fin (2 * n - 1), ContDiff ℝ ∞ (β_α α) ∧ HasCompactSupport (β_α α)) ∧
      (∀ a ∈ ClassC (2 * n - 1),
        (∃ K : Set (Cn n), IsCompact K ∧ K ⊆ chart.V ∧
          ∀ y ∈ halfSpaceClosed (2 * n - 1), y ∉ chart.Φ '' K → a y = 0) →
        ∀ y ∈ halfSpaceClosed (2 * n - 1),
          partialNormal a y =
            β y * Lbar_n_chart a y -
              ∑ α : Fin (2 * n - 1), β_α α y * partialTangential α a y)) := by
  refine ⟨?_, ?_⟩
  · -- First conjunct: negative-norm estimate
    obtain ⟨χ₀, hχ₀_sm, hχ₀_supp, hχ₀_tsupp, hχ₀_one⟩ := drn_exists_chi0 S chart
    set β : ChartSpace n → ℂ := fun y =>
      (χ₀ y : ℂ) * ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ)
    set β_α : Fin (2 * n - 1) → ChartSpace n → ℂ := fun α y =>
      (χ₀ y : ℂ) * ((nu_r S chart.L (chart.Φinv y))⁻¹ : ℂ) *
        conj (ellCoeff chart S.normalIdx
          ⟨α.val, Nat.lt_of_lt_of_le α.isLt (Nat.sub_le (2 * n) 1)⟩ y)
    have hdecomp := drn_decomp S chart hχ₀_sm hχ₀_supp hχ₀_tsupp hχ₀_one
    have hβ_sm : ContDiff ℝ ∞ β := hdecomp.1.1
    have hβ_supp : HasCompactSupport β := hdecomp.1.2
    have hβ_tsupp : tsupport β ⊆ chart.Φ '' chart.W := by
      have hsub : Function.support β ⊆ tsupport χ₀ := by
        intro y hy
        apply subset_tsupport
        intro h0
        apply hy
        simp [β, h0]
      exact (closure_minimal hsub (isClosed_tsupport χ₀)).trans hχ₀_tsupp
    have hβα_sm : ∀ α, ContDiff ℝ ∞ (β_α α) := fun α => (hdecomp.2.1 α).1
    have hβα_supp : ∀ α, HasCompactSupport (β_α α) := fun α => (hdecomp.2.1 α).2
    set M_β : ℝ := sSup (Set.range fun y : ChartSpace n => ‖β y‖)
    set Kbar : Fin (2 * n - 1) → ℝ := fun α => sSup (Set.range fun r : ℝ =>
      ∫ ζ : TangentialSpace (2 * n - 1),
        japaneseBracket ζ ^ (1 : ℝ) * ‖fourierIntegralRd (fun x => β_α α (x, r)) ζ‖)
    have hM_nn : 0 ≤ M_β := by
      obtain ⟨B, hB⟩ := hβ_sm.continuous.bounded_above_of_compact_support hβ_supp
      have hbdd : BddAbove (Set.range fun y : ChartSpace n => ‖β y‖) :=
        ⟨B, by rintro _ ⟨y, rfl⟩; exact hB y⟩
      exact le_trans (norm_nonneg (β 0)) (le_csSup hbdd ⟨0, rfl⟩)
    have hK_nn : ∀ α : Fin (2 * n - 1), 0 ≤ Kbar α := fun α => by
      have hdec := fourierDecayUniform (hβα_sm α) (hβα_supp α) (M := 1) zero_le_one
      have h0 : 0 ≤ ∫ ζ : TangentialSpace (2 * n - 1),
          japaneseBracket ζ ^ (1 : ℝ) * ‖fourierIntegralRd (fun x => β_α α (x, 0)) ζ‖ :=
        MeasureTheory.integral_nonneg fun ζ => mul_nonneg
          (Real.rpow_pos_of_pos (japaneseBracket_pos ζ) 1).le (norm_nonneg _)
      exact le_trans h0 (le_csSup hdec.2 ⟨0, rfl⟩)
    set C₀ : ℝ := M_β * (Real.sqrt (kappaMin S chart))⁻¹
    set C₁ : ℝ := fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) *
      (∑ α : Fin (2 * n - 1), Kbar α) * (Real.sqrt (kappaMin S chart))⁻¹
    set C_r : ℝ := Real.sqrt (2 * (n : ℝ)) * (1 + C₀ + C₁)
    have hκ_pos : 0 < kappaMin S chart := kappaMin_pos S chart
    have hC₀_nn : 0 ≤ C₀ := mul_nonneg hM_nn (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have hC₁_nn : 0 ≤ C₁ := by
      have hsum_nn : 0 ≤ ∑ α : Fin (2 * n - 1), Kbar α := Finset.sum_nonneg fun α _ => hK_nn α
      exact mul_nonneg (mul_nonneg (mul_nonneg (fourierScale_pos _).le (by positivity)) hsum_nn)
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    have h2n_pos : (0 : ℝ) < 2 * (n : ℝ) := by
      have hn : 0 < n := S.hn
      positivity
    have hCr_pos : 0 < C_r := by
      dsimp only [C_r]
      positivity
    refine ⟨C_r, hCr_pos, fun a ha ⟨K, hK, hKV, ha_supp⟩ => ?_⟩
    intro aAmb
    set X : ℝ := Real.sqrt (S.scalarNormSq ((chart.L S.normalIdx).applyBar aAmb))
    set Y : ℝ := Real.sqrt (S.scalarNormSq aAmb)
    have hX_nn : 0 ≤ X := Real.sqrt_nonneg _
    have hY_nn : 0 ≤ Y := Real.sqrt_nonneg _
    have hstep1 := drn_tanNorm_sub_sum_le S chart hβ_sm hβ_supp hβ_tsupp hβα_sm hβα_supp
      ha hKV ha_supp (hdecomp.2.2 a ha ⟨K, hK, hKV, ha_supp⟩)
    have hstep2 := drn_step2_bound S chart hβ_sm hβ_supp hβ_tsupp ha hK hKV ha_supp
    have hstep3 : ∀ α : Fin (2 * n - 1),
        tanNormSqENN (-1) (fun y => β_α α y * partialTangential α a y) ≤
          ENNReal.ofReal
            ((fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar α *
              (Real.sqrt (kappaMin S chart))⁻¹ * Y) ^ 2) := fun α =>
      drn_step3_bound S chart (hβα_sm α) (hβα_supp α) α ha hK hKV ha_supp
    set B₀ : ℝ := M_β * (Real.sqrt (kappaMin S chart))⁻¹ * X
    set B_α : Fin (2 * n - 1) → ℝ := fun α =>
      fourierScale (2 * n - 1) * (2 : ℝ) ^ ((1 : ℝ) / 2) * Kbar α *
        (Real.sqrt (kappaMin S chart))⁻¹ * Y
    have hB₀_nn : 0 ≤ B₀ := mul_nonneg hC₀_nn hX_nn
    have hBα_nn : ∀ α, 0 ≤ B_α α := fun α =>
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (fourierScale_pos _).le (by positivity))
        (hK_nn α)) (inv_nonneg.mpr (Real.sqrt_nonneg _))) hY_nn
    have hsum_bd :
        tanNormSqENN (-1) (fun y =>
          β y * (open Classical in
            if y ∈ chart.Φ '' chart.W then
              ∑ μ : Fin (2 * n), conj (ellCoeff chart S.normalIdx μ y) * partialChart μ a y
            else 0)) +
          ∑ α : Fin (2 * n - 1), tanNormSqENN (-1) (fun y => β_α α y * partialTangential α a y) ≤
        ENNReal.ofReal (B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2) := by
      calc tanNormSqENN (-1) _ + ∑ α, tanNormSqENN (-1) _
          ≤ ENNReal.ofReal (B₀ ^ 2) + ∑ α : Fin (2 * n - 1), ENNReal.ofReal (B_α α ^ 2) :=
            add_le_add hstep2 (Finset.sum_le_sum fun α _ => hstep3 α)
        _ = ENNReal.ofReal (B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun α _ => sq_nonneg _),
              ← ENNReal.ofReal_add (sq_nonneg _) (Finset.sum_nonneg fun α _ => sq_nonneg _)]
    have hsum_sq_le : B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2 ≤
        (B₀ + ∑ α : Fin (2 * n - 1), B_α α) ^ 2 := by
      let fOpt : Option (Fin (2 * n - 1)) → ℝ := fun u => Option.elim u B₀ B_α
      have hf_nn : ∀ u, 0 ≤ fOpt u := fun u => Option.casesOn u hB₀_nn hBα_nn
      have h1 : B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2 =
          ∑ u : Option (Fin (2 * n - 1)), fOpt u ^ 2 := by
        rw [Fintype.sum_option]; rfl
      have h2 : B₀ + ∑ α : Fin (2 * n - 1), B_α α =
          ∑ u : Option (Fin (2 * n - 1)), fOpt u := by
        rw [Fintype.sum_option]; rfl
      rw [h1, h2, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun v _ => hf_nn v) hu) (hf_nn u)
    have hlin_le : B₀ + ∑ α : Fin (2 * n - 1), B_α α ≤ (1 + C₀ + C₁) * (X + Y) := by
      have hsum_Bα : ∑ α : Fin (2 * n - 1), B_α α = C₁ * Y := by
        dsimp only [B_α, C₁]
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
      rw [hsum_Bα]
      change C₀ * X + C₁ * Y ≤ (1 + C₀ + C₁) * (X + Y)
      nlinarith
    have hfinal_sq : (2 * (n : ℝ)) * (B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2) ≤
        (C_r * (X + Y)) ^ 2 := by
      have h1 : B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2 ≤ ((1 + C₀ + C₁) * (X + Y)) ^ 2 :=
        hsum_sq_le.trans (pow_le_pow_left₀ (add_nonneg hB₀_nn (Finset.sum_nonneg fun α _ => hBα_nn α))
          hlin_le 2)
      calc (2 * (n : ℝ)) * (B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2)
          ≤ (2 * (n : ℝ)) * ((1 + C₀ + C₁) * (X + Y)) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 h2n_pos.le
        _ = (Real.sqrt (2 * (n : ℝ))) ^ 2 * ((1 + C₀ + C₁) * (X + Y)) ^ 2 := by
            rw [Real.sq_sqrt h2n_pos.le]
        _ = (C_r * (X + Y)) ^ 2 := by
            dsimp only [C_r]; ring
    calc tanNormSqENN (-1) (partialNormal a)
        ≤ ENNReal.ofReal (2 * (n : ℝ)) *
            (tanNormSqENN (-1) _ + ∑ α, tanNormSqENN (-1) _) := hstep1
      _ ≤ ENNReal.ofReal (2 * (n : ℝ)) *
            ENNReal.ofReal (B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2) := by gcongr
      _ = ENNReal.ofReal ((2 * (n : ℝ)) * (B₀ ^ 2 + ∑ α : Fin (2 * n - 1), B_α α ^ 2)) :=
          (ENNReal.ofReal_mul h2n_pos.le).symm
      _ ≤ ENNReal.ofReal ((C_r * (X + Y)) ^ 2) := ENNReal.ofReal_le_ofReal hfinal_sq
  · -- Second conjunct: decomposition for any cutoff `χ₀`
    intro χ₀ hχ₀_sm hχ₀_supp hχ₀_tsupp hχ₀_one
    exact drn_decomp S chart hχ₀_sm hχ₀_supp hχ₀_tsupp hχ₀_one

end Catlin.C87

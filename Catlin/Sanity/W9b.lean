import Catlin.C83.W9b.DatumF
import Catlin.Sanity.W9a

/-!
# Catlin.Sanity.W9b

Non-vacuity, non-vanishing (`datumFRaw ≠ 0`), exact constant evaluation, shell geometry,
`familyStanding` pipeline, and degenerate/junk-value sanity suite for Chapter `W9b`
(`FamilyStanding`, `Small`, `DatumF`).

## Verified checks (0 `sorry`, 0 `axiom`)

1. **Coordinate splittings & canonical cutoff `chi0` / `constCChi` (`FamilyStanding.lean`)**:
   * Verifies `joinSplit` / `projPrime` / `projDoublePrime` / `projTan` / `joinTan` and exact
     Pythagorean norm identity on `ℂ³`.
   * Proves via the Mean Value Theorem (`exists_deriv_eq_slope`) that `∃ s₀ ∈ (0, 1),
     deriv chi0 s₀ = -1`, hence `2 ≤ constCChi` (`constCChi` strictly exceeds its trivial lower
     bound `1`).
2. **Siegel model in `ℂ²` (`n = 2, q = 1, η = 2 > 1`) for `familyStanding` & `small`
   (`FamilyStanding.lean`, `Small.lean`)**:
   * In `W9` coordinates `(z_1, z_2)` (`normalIdx = 1`, `rSiegelW9(z) = 2 Re(z_2) + ‖z_1‖²`),
     evaluates `topJacMatrix tanEmbedW9 = 1`, proving
     `constCm 2 1 1 = 1 / √2 ≤ 1 = ‖(topJacMatrix tanEmbedW9).det‖` across all of `(0, 1]`.
   * Exercises `exists_sigma2_of_normalizedFamily` on `siegel_normalizedFamily_W9_std`, constructs
     explicit small parameters satisfying `IsSmallRaw`, proves non-emptiness of `shellInner` and
     `shellInner ⊆ shellOuter ⊆ ball 0 (RS * σ)`.
   * Verifies the end-to-end `familyStanding.mkOfMinor` → `eventually_small` → `exists_small` →
     `datumF` (`C^∞`, `∂̄ F_σ = 0` on `Ω`, `F_σ = 0` on `S_σ`) pipeline.
3. **Genuine non-vanishing, `∂̄`-closedness, and shell vanishing of `datumFRaw` (`DatumF.lean`)**:
   * Constructs a concrete singular-outside-`Ω` holomorphic function `hModel(z) = (z_2 - 1)⁻¹` on
     the half-space `Ω_H = {z ∈ ℂ² : Re z_2 < 0}` and proves simultaneously:
     - `datumFRaw 1 1 r1 0 σ hModel ≠ 0` on `Ω_H` (explicit interior witness via MVT on `eta0`),
     - `ContDiffOn ℝ ∞ (datumFRaw 1 1 r1 0 σ hModel) Ω_H`,
     - `∀ z ∈ Ω_H, C87.dbarCoord (datumFRaw 1 1 r1 0 σ hModel) z = 0`,
     - `∀ z ∈ shellOuter 1 0 c' KS σ, datumFRaw 1 1 r1 0 σ hModel z = 0`.
4. **Degenerate and out-of-range falsity / junk-value checks**:
   * `IsEmpty (familyStanding ...)` at `n = 0`, `n = 1`, `q = 0`, `q = n` (top degree!), and
     `p > n`; `constCm = 0` for `q > n - 1`; `shellOuter = ∅` and `datumAlpha = 0` for `σ ≤ 0`.
-/

set_option autoImplicit false

open Catlin Catlin.C83
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.Sanity.W9b

/-! ## 1. Coordinate splittings on `ℂ³` and Mean Value Theorem check on `chi0`, `constCChi` -/

theorem split_and_pythagoras_check (z : Cn 3) :
    W9.joinSplit (W9.projPrime 2 z) (W9.projDoublePrime 2 z) = z ∧
      ‖z‖ ^ 2 = ‖W9.projPrime 2 z‖ ^ 2 + ‖W9.projDoublePrime 2 z‖ ^ 2 ∧
      W9.joinTan (W9.projTan z) (z ⟨2, by decide⟩) = z :=
  ⟨W9.joinSplit_projPrime_projDoublePrime z,
    W9.norm_sq_eq_projPrime_add_projDoublePrime (by decide) z,
    W9.joinTan_projTan (by decide) z⟩

/-- By the Mean Value Theorem on `[0, 1]`, `deriv chi0` attains `-1` at some `s₀ ∈ (0, 1)`, so
`2 ≤ constCChi`. -/
theorem exists_deriv_chi0_eq_neg_one_and_two_le_constCChi :
    (∃ s₀ ∈ Set.Ioo (0 : ℝ) 1, deriv W9.chi0 s₀ = -1) ∧ 2 ≤ W9.constCChi := by
  have hdiff : Differentiable ℝ W9.chi0 := W9.contDiff_chi0.differentiable (by simp)
  obtain ⟨s₀, hs₀, hslope⟩ := exists_deriv_eq_slope W9.chi0 zero_lt_one
    hdiff.continuous.continuousOn hdiff.differentiableOn
  rw [W9.chi0_eq_one_of_nonpos le_rfl, W9.chi0_eq_zero_of_one_le le_rfl] at hslope
  have hval : deriv W9.chi0 s₀ = -1 := by linarith
  refine ⟨⟨s₀, hs₀, hval⟩, ?_⟩
  have hbd := W9.abs_deriv_chi0_le_sub_one s₀
  rw [hval, abs_neg, abs_one] at hbd
  linarith

/-! ## 2. Siegel model in `ℂ²` (`n = 2, q = 1, η = 2 > 1`): minor, constants, shells, smallness -/

/-- Siegel hypersurface defining function `r(z_1, z_2) = 2 Re(z_2) + ‖z_1‖²` in `W9` coordinates on
`ℂ²` (`normalIdx = 1`, tangential coordinate `z_1` in slot `0`). -/
noncomputable def rSiegelW9 (z : Cn 2) : ℝ :=
  2 * (z 1).re + ‖z 0‖ ^ 2

/-- Standard `W9` tangential embedding `x ↦ (x_0, 0) : ℂ¹ →L[ℂ] ℂ²`. -/
noncomputable abbrev tanEmbedW9 : Cn 1 →L[ℂ] Cn 2 :=
  Sanity.W6b.stdEmbed (by decide : 1 ≤ 2)

/-- `tanEmbedW9` is a `W9.NormalizedFamily` of contact order `η = 2 > 1` on `rSiegelW9`. -/
theorem siegel_normalizedFamily_W9_std :
    W9.NormalizedFamily (0 : Cn 2) Set.univ rSiegelW9 1
      (Set.Ioc 0 1) (fun _ => tanEmbedW9) 1 1 1 2 := by
  obtain ⟨hfam0, happr0⟩ := Sanity.W6b.normalizedFamily_shifted_stdEmbed le_rfl (by decide : 1 ≤ 2) 0
  have hfn : (fun (σ : ℝ) (x : Cn 1) => (0 : Cn 2) + tanEmbedW9 x) = fun _ x => tanEmbedW9 x := by
    funext _ x
    exact zero_add _
  rw [hfn] at hfam0 happr0
  exact
    { hq_pos := le_rfl
      hq_le := by decide
      η_pos := by norm_num
      C₀_pos := zero_lt_one
      c₀_pos := zero_lt_one
      C₁_pos := zero_lt_one
      index_subset := subset_rfl
      zero_mem_closure := Sanity.W6b.zero_mem_closure_Ioc_one
      holo := hfam0.holo
      fderiv_le := hfam0.fderiv_le
      exists_minor := hfam0.exists_minor
      approaches := happr0
      contact := ⟨1, zero_lt_one, fun σ _ _ => ⟨Set.subset_univ _, fun x hx => by
        have hx_lt : ‖x‖ < σ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
        have h0 : tanEmbedW9 x 0 = x 0 :=
          Sanity.W6b.stdEmbed_apply_castLE (by decide : 1 ≤ 2) x 0
        have h1 : tanEmbedW9 x 1 = 0 :=
          Sanity.W6b.stdEmbed_apply_of_ge (by decide : 1 ≤ 2) x (by decide : 1 ≤ (1 : Fin 2).val)
        have hnsq : ‖x 0‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
        have hr : rSiegelW9 (tanEmbedW9 x) = ‖x‖ ^ 2 := by
          simp [rSiegelW9, h0, h1, hnsq]
        rw [hr, abs_of_nonneg (sq_nonneg ‖x‖), one_mul, Real.rpow_two]
        exact pow_le_pow_left₀ (norm_nonneg x) hx_lt.le 2⟩⟩ }

/-- On `tanEmbedW9 : ℂ¹ → ℂ²`, `topJacMatrix = 1` and
`constCm 2 1 1 = 1 / √2 ≤ ‖det (topJacMatrix tanEmbedW9)‖ = 1`. -/
theorem siegel_topJacMatrix_and_constCm :
    W9.topJacMatrix tanEmbedW9 = 1 ∧
      W9.constCm 2 1 1 = 1 / Real.sqrt 2 ∧
      W9.constCm 2 1 1 ≤ ‖(W9.topJacMatrix tanEmbedW9).det‖ := by
  have hmat : W9.topJacMatrix tanEmbedW9 = 1 :=
    (W9.topJacMatrix_eq_holJacSubmatrix (by decide : 1 ≤ 2) _).trans
      (Sanity.W6b.holJacSubmatrix_stdEmbed (by decide : 1 ≤ 2) 0)
  have hcm : W9.constCm 2 1 1 = 1 / Real.sqrt 2 := by
    rw [W9.constCm_eq_div_sqrt]
    norm_num
  refine ⟨hmat, hcm, ?_⟩
  rw [hmat, Matrix.det_one, norm_one, hcm]
  have hsq : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  exact div_le_one_of_le₀ hsq (Real.sqrt_nonneg 2)

/-- `exists_sigma2_of_normalizedFamily` and non-empty `shellInner ⊆ shellOuter` on the Siegel
family in `ℂ²`. -/
theorem siegel_sigma2_and_nonempty_shells :
    (∃ σ₂ : ℝ, 0 < σ₂ ∧
      ∀ σ ∈ Set.Ioc (0 : ℝ) 1, σ ≤ σ₂ →
        σ ≤ 1 ∧ ‖Sanity.W6b.tanEmbed 1 0‖ + 1 * σ < 1 ∧
        ((2 - 1 : ℕ).choose (1 - 1) : ℝ) * (1 : ℝ) ^ (2 * 1 - 2) *
          (W9.tangencyTau 2 2 1 1 1 2 ‖Sanity.W6b.tanEmbed 1 0‖ σ) ^ 2 ≤ 1 ^ 2 / 2) ∧
      (W9.shellInner 1 (0 : Cn 2) 1 3 (1 / 2)).Nonempty ∧
      W9.shellInner 1 (0 : Cn 2) 1 3 (1 / 2) ⊆ W9.shellOuter 1 (0 : Cn 2) 1 3 (1 / 2) := by
  have hex := W9.exists_sigma2_of_normalizedFamily
    Sanity.W9a.siegel_normalizedFamily_W9 (by norm_num : (1 : ℝ) < 2)
    zero_lt_one (by norm_num : (0 : ℝ) < 2) zero_lt_one zero_lt_one
  refine ⟨hex, ?_, W9.shellInner_subset_shellOuter 1 (0 : Cn 2) zero_lt_one (by norm_num)⟩
  -- Point `z = (1, 0) ∈ ℂ²` has `‖z'‖ = 1 ∈ ((7/4)*(1/2), (9/4)*(1/2)) = (7/8, 9/8)` and `‖z''‖ = 0`:
  refine ⟨Cn.e 0, ?_⟩
  have hp1 : ‖W9.projPrime 1 (Cn.e 0 : Cn 2) - W9.projPrime 1 (0 : Cn 2)‖ = 1 := by
    rw [W9.projPrime_zero, sub_zero]
    have hsq : ‖W9.projPrime 1 (Cn.e 0 : Cn 2)‖ ^ 2 = 1 ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [W9.projPrime, Cn.e]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hp2 : ‖W9.projDoublePrime 1 (Cn.e 0 : Cn 2) - W9.projDoublePrime 1 (0 : Cn 2)‖ = 0 := by
    rw [W9.projDoublePrime_zero, sub_zero]
    have hsq : ‖W9.projDoublePrime 1 (Cn.e 0 : Cn 2)‖ ^ 2 = 0 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one]
      simp [W9.projDoublePrime, Cn.e]
    exact sq_eq_zero_iff.mp hsq
  change (7 / 4 : ℝ) * 1 * (1 / 2) < ‖W9.projPrime 1 (Cn.e 0 : Cn 2) - W9.projPrime 1 (0 : Cn 2)‖ ∧
    ‖W9.projPrime 1 (Cn.e 0 : Cn 2) - W9.projPrime 1 (0 : Cn 2)‖ < (9 / 4 : ℝ) * 1 * (1 / 2) ∧
    ‖W9.projDoublePrime 1 (Cn.e 0 : Cn 2) - W9.projDoublePrime 1 (0 : Cn 2)‖ <
      (3 - 1 / 2 : ℝ) * (1 / 2)
  rw [hp1, hp2]
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Concrete `IsSmallRaw` check on `(0, 1]` at `η = 2`. -/
theorem isSmallRaw_concrete_check :
    let KStar := W9.constKStar 1 3 1 1 8 1 2 1
    let theta0 := W9.constTheta0 (1 / 2) (1 / 4) 8 1 2
    let σ := min (min (1 / 2) (1 / (8 * KStar))) theta0
    0 < σ ∧ W9.IsSmallRaw (Set.Ioc 0 1) 1 1 1 KStar 2 theta0 0 σ ∧ σ ^ (2 : ℝ) ≤ σ := by
  intro KStar theta0 σ
  have hK : 0 < KStar := W9.constKStar_pos zero_le_one (by norm_num) zero_le_one zero_le_one
    (by norm_num) zero_le_one zero_le_two zero_le_one
  have hθ : 0 < theta0 := W9.constTheta0_pos (by norm_num) (by norm_num) (by norm_num)
    zero_le_one zero_le_two
  have hσ_pos : 0 < σ := lt_min (lt_min (by norm_num) (by positivity)) hθ
  have hσ_le_half : σ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hσ_le_K : σ ≤ 1 / (8 * KStar) := (min_le_left _ _).trans (min_le_right _ _)
  have hσ_le_θ : σ ≤ theta0 := min_le_right _ _
  have hraw : W9.IsSmallRaw (Set.Ioc 0 1) 1 1 1 KStar 2 theta0 0 σ :=
    { mem_SigmaPrime := ⟨hσ_pos, by linarith⟩
      S1 := by simp; linarith
      norm_w_le := by norm_num
      KStar_mul_le := by
        calc KStar * σ ≤ KStar * (1 / (8 * KStar)) := mul_le_mul_of_nonneg_left hσ_le_K hK.le
          _ = (1 / 8 : ℝ) * (KStar / KStar) := by ring
          _ = 1 / 8 := by rw [div_self hK.ne', mul_one]
      rpow_eta_sub_one_le := by
        have hexp : (2 : ℝ) - 1 = 1 := by ring
        rw [hexp, Real.rpow_one]
        exact hσ_le_θ }
  exact ⟨hσ_pos, hraw, (hraw.delta_le_σ hσ_pos (by norm_num)).1⟩

/-- End-to-end `familyStanding` → `small` → `datumF` pipeline check: for any `st : W9.standing 2 p 1`
whose local defining function is `rSiegelW9` on `st.S.Vr = Set.univ` (`normalIdx = 1`, `c_* = 2`),
`mkOfMinor` yields `fs : W9.familyStanding 2 p 1` admitting `small fs σ` with `0 < fs.delta σ ≤ σ ≤ 1`
and smooth `∂̄`-closed `datumF` vanishing on `fs.shellS σ`. -/
theorem siegel_familyStanding_pipeline {p : ℕ} (st : W9.standing 2 p 1)
    (hVr : st.S.Vr = Set.univ) (hr : st.S.r = rSiegelW9)
    {h : Cn 2 → ℂ} (hh : DifferentiableOn ℂ h st.S.Ω) :
    ∃ (fs : W9.familyStanding 2 p 1) (σ : ℝ),
      W9.small fs σ ∧
        fs.delta σ ≤ σ ∧
        σ ≤ 1 ∧
        ContDiffOn ℝ ∞ (W9.datumF fs σ h) st.S.Ω ∧
        (∀ z ∈ st.S.Ω, st.S.dbar (W9.datumF fs σ h) z = 0) ∧
        (∀ z ∈ fs.shellS σ, W9.datumF fs σ h z = 0) := by
  have hfam : W9.NormalizedFamily 0 st.S.Vr st.S.r 1
      (Set.Ioc 0 1) (fun _ => tanEmbedW9) 1 1 1 2 := by
    rw [hVr, hr]
    exact siegel_normalizedFamily_W9_std
  let fs : W9.familyStanding 2 p 1 :=
    W9.familyStanding.mkOfMinor st le_rfl hfam (by norm_num) (Set.Ioc 0 1) subset_rfl
      Sanity.W6b.zero_mem_closure_Ioc_one (fun _ _ => siegel_topJacMatrix_and_constCm.2.2)
  obtain ⟨σ, hsmall⟩ := fs.exists_small
  exact ⟨fs, σ, hsmall, hsmall.delta_le_σ, hsmall.le_one,
    W9.contDiffOn_datumF_of_holo fs σ st.S.isOpen_Ω hh,
    fun z hz => W9.dbar_datumF_eq_zero_on_Ω fs σ hh hz,
    fun z hz => W9.datumF_eq_zero_on_shellS fs hsmall.σ_pos h hz⟩

/-! ## 3. Non-vanishing (`datumFRaw ≠ 0`), smoothness, `∂̄`-closedness, and shell vanishing -/

/-- Open half-space `Ω_H = {z ∈ ℂ² : Re z_2 < 0}` and model holomorphic function
`hModel(z) = (z_2 - 1)⁻¹` with a pole at `z_2 = 1 ∉ Ω_H` (mimicking `c83:aux:W9-holo-h` (2)). -/
def halfSpace2 : Set (Cn 2) :=
  {z : Cn 2 | (z 1).re < 0}

noncomputable def hModel (z : Cn 2) : ℂ :=
  (z 1 - 1)⁻¹

theorem isOpen_halfSpace2 : IsOpen halfSpace2 :=
  isOpen_lt ((Complex.reCLM.comp ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).restrictScalars ℝ)).continuous)
    continuous_const

theorem differentiableOn_hModel : DifferentiableOn ℂ hModel halfSpace2 := by
  have hcoord : Differentiable ℂ (fun z : Cn 2 => z 1 - 1) :=
    ((EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).differentiable).sub (differentiable_const 1)
  refine hcoord.differentiableOn.inv fun z hz => sub_ne_zero.mpr ?_
  intro heq
  have hre : (z 1).re < 0 := hz
  rw [heq] at hre
  norm_num at hre

/-- Unconditional verification on `(Ω_H, hModel)` that `F := datumFRaw 1 1 1 0 (1/2) hModel` is:
1. **genuinely non-zero** inside `Ω_H` (`∃ z ∈ Ω_H, F z ≠ 0`),
2. `C^∞` on `Ω_H`,
3. `∂̄`-closed (`dbarCoord F z = 0`) everywhere on `Ω_H`, and
4. identically `0` on `shellOuter 1 0 1 3 (1/2)`. -/
theorem datumFRaw_nonvanishing_smooth_dbarClosed_and_shellZero :
    let F : PQForm 2 1 1 := W9.datumFRaw 1 1 1 0 (1 / 2) hModel
    (∃ z ∈ halfSpace2, F z ≠ 0) ∧
      ContDiffOn ℝ ∞ F halfSpace2 ∧
      (∀ z ∈ halfSpace2, C87.dbarCoord F z = 0) ∧
      (∀ z ∈ W9.shellOuter 1 0 1 3 (1 / 2), F z = 0) := by
  intro F
  obtain ⟨⟨s₀, hs₀, hderiv_s₀⟩, _⟩ := exists_deriv_chi0_eq_neg_one_and_two_le_constCChi
  -- At `s_* = (1 + s₀) / 2 ∈ (1/2, 1)`, `deriv (eta0 1) s_* = -2 ≠ 0`:
  let sStar : ℝ := (1 + s₀) / 2
  have hsStar_pos : 0 < sStar := by dsimp [sStar]; linarith [hs₀.1]
  have hderiv_eta : deriv (W9.eta0 1) sStar = -2 := by
    rw [W9.deriv_eta0 one_ne_zero sStar]
    have harg : (sStar - (1 : ℝ) / 2) / ((1 : ℝ) / 2) = s₀ := by
      dsimp [sStar]
      ring
    rw [harg, hderiv_s₀]
    ring
  -- Interior witness `zStar = ((sStar / 2 : ℝ), -1) ∈ halfSpace2`:
  let zStar : Cn 2 := Cn.mk ![((sStar / 2 : ℝ) : ℂ), (-1 : ℂ)]
  have hzStar_mem : zStar ∈ halfSpace2 := by
    change (zStar 1).re < 0
    simp [zStar]
  have hzStar_0 : ‖zStar 0 - (0 : Cn 2) 0‖ = sStar / 2 := by
    have h0 : zStar 0 - (0 : Cn 2) 0 = ((sStar / 2 : ℝ) : ℂ) := by simp [zStar]
    rw [h0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hsStar_pos)]
  have halpha_ne : W9.datumAlphaCoeff 1 (0 : Cn 2) (1 / 2) 0 zStar ≠ 0 := by
    rw [W9.datumAlphaCoeff_eq_radial one_ne_zero (by norm_num : (0 : ℝ) < 1 / 2), hzStar_0]
    have hdiv : (sStar / 2) / (1 / 2 : ℝ) = sStar := by ring
    rw [hdiv, hderiv_eta]
    exact Complex.ofReal_ne_zero.mpr (div_ne_zero (by norm_num) (by positivity))
  have hh_ne : hModel zStar ≠ 0 := by
    change (zStar 1 - 1)⁻¹ ≠ 0
    have h1 : zStar 1 - 1 = (-2 : ℂ) := by
      simp [zStar]
      norm_num
    rw [h1]
    exact inv_ne_zero (by norm_num)
  have hF_ne : F zStar ≠ 0 := by
    intro h0
    have hn := congrArg Norm.norm h0
    rw [norm_zero, W9.norm_datumFRaw_of_le (by decide) (by decide), Fin.prod_univ_one] at hn
    exact mul_ne_zero (norm_ne_zero_iff.mpr hh_ne) (norm_ne_zero_iff.mpr halpha_ne) hn
  refine ⟨⟨zStar, hzStar_mem, hF_ne⟩,
    W9.contDiffOn_datumFRaw zero_lt_one 0 (1 / 2)
      (differentiableOn_hModel.contDiffOn_real isOpen_halfSpace2 le_rfl),
    fun z hz => W9.dbarCoord_datumFRaw_eq_zero zero_lt_one 0 (1 / 2)
      (differentiableOn_hModel.differentiableAt (isOpen_halfSpace2.mem_nhds hz)),
    fun z hz => ?_⟩
  apply W9.datumFRaw_eq_zero_of_norm_prime_ge le_rfl (by decide) zero_lt_one
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hgt : (3 / 2 : ℝ) * 1 * (1 / 2) < ‖W9.projPrime 1 z - W9.projPrime 1 (0 : Cn 2)‖ := hz.1
  rw [Nat.cast_one, Real.sqrt_one]
  linarith

/-! ## 4. Degenerate and out-of-range falsity / junk-value checks -/

theorem degenerate_and_junk_checks :
    IsEmpty (W9.familyStanding 0 0 0) ∧
      IsEmpty (W9.familyStanding 1 0 1) ∧
      IsEmpty (W9.familyStanding 2 0 0) ∧
      IsEmpty (W9.familyStanding 2 0 2) ∧
      IsEmpty (W9.familyStanding 2 3 1) ∧
      W9.constCm 2 2 1 = 0 ∧
      W9.shellOuter 1 (0 : Cn 2) 1 3 0 = ∅ ∧
      W9.eta0 0 5 = 1 ∧
      W9.datumAlpha 1 (0 : Cn 2) 0 0 = 0 ∧
      W9.datumFRaw 3 1 1 (0 : Cn 2) 1 hModel = 0 ∧
      W9.datumFRaw 1 3 1 (0 : Cn 2) 1 hModel = 0 :=
  ⟨W9.isEmpty_familyStanding_dim_zero 0 0,
    W9.isEmpty_familyStanding_dim_one 0 1,
    W9.isEmpty_familyStanding_zero_q 2 0,
    W9.isEmpty_familyStanding_top_q 2 0,
    W9.isEmpty_familyStanding_p_gt (by decide),
    W9.constCm_eq_zero_of_gt (by decide) 1,
    W9.shellOuter_eq_empty_of_nonpos 1 0 zero_le_one le_rfl,
    W9.eta0_zero_param 5,
    W9.datumAlpha_of_nonpos_σ zero_le_one le_rfl 0 0,
    PQForm.eq_zero_of_lt_left (by decide) _,
    PQForm.eq_zero_of_lt_right (by decide) _⟩

end Catlin.Sanity.W9b

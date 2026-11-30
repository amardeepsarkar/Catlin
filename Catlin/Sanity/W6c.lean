import Catlin.C87.W6c.Thm34Setting
import Catlin.C87.W6c.TNotation
import Catlin.C87.W6c.BadSequence
import Catlin.Sanity.W6a

/-!
# Catlin.Sanity.W6c

Non-vacuity and worked computation sanity suite for the 3 definition and convention nodes of `W6c`
(`c87:conv:W6-thm34`, `c87:conv:W6-T-notation`, `c87:def:W6-bad-sequence`).

Verified checks (all proved unconditionally in full):
1. `thm34Setting` instantiated on the half-space `Ω₁ = {z ∈ ℂ¹ : 2 Re(z₀) < 0}` (`modelThm34` and
   `modelThm34Unit`, using `Catlin.Sanity.W6a.Dq_rHalf1_eq_one`), verifying `D = 1`, `T' = 1`,
   `N = 1`, `K = 1`, `η₀ = 1 / 2`, `frontier halfSpace1 ∩ Set.univ = {z | rHalf1 z = 0}`, all
   Convention 24.2 exponent bounds, and `thm34Setting.translate` from `i e₀ ∈ bΩ₁`.
2. `TNotation` evaluated on `modelThm34.toTNotation` (`n = 1, q = 1, D = 1`: `T₀ = 3, T = 4,
   ε₀ = 1`), fractional exponent `(n = 2, q = 1, D = 3)` (`T' = 3 / 2, N = 1, T₀ = 4, T = 6,
   ε₀ = 1`), and `(n = 3, q = 1, D = 5 / 2)` (`T' = 25 / 16, N = 1, T₀ = 4, T = 7, ε₀ = 7 / 8`
   strictly inside `(0, 1)`), plus `thm34Setting.withEps0`.
3. `hasJacMinorGe` and `badSequence`: verified `hasJacMinorGe` at `q = n = 1` (`id`), at `q = 1,
   n = 2` (`ζ ↦ (0, ζ)`), and at `q = 2, n = 3` with swapped rows via
   `hasJacMinorGe_iff_exists_submatrix`; verified simultaneous satisfiability of the first 6
   fields of `badSequence`; and proved unconditionally that
   `¬ ∃ σ g, badSequence modelThm34Unit σ g` (confirming Theorem 3.4 on `halfSpace1` and ruling out
   any degenerate witness for `badSequence`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology
open Catlin Catlin.C87.W6 Catlin.Sanity.W6a

namespace Catlin.Sanity.W6c

/-! ## 1. Standing Theorem 3.4 setting (`c87:conv:W6-thm34`) -/

theorem Dq_rHalf1_lt_top : Catlin.C87.Dq rHalf1 0 1 < ⊤ := by
  rw [Dq_rHalf1_eq_one]
  exact ENNReal.one_lt_top

/-- Concrete `thm34Setting 1 1` witness on `halfSpace1 = {z ∈ ℂ¹ : 2 Re(z₀) < 0}` with
`ε = 1 / 2`, `C₀ = 2`, `c₀ = 1`. -/
noncomputable def modelThm34 : thm34Setting 1 1 :=
  thm34Setting.ofSetting setting_halfSpace1 Dq_rHalf1_lt_top
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) < 1)

/-- Unit-normalized `thm34Setting 1 1` witness (`ε = 1, C₀ = 1, c₀ = 1`) on `halfSpace1`. -/
noncomputable def modelThm34Unit : thm34Setting 1 1 :=
  thm34Setting.ofSetting setting_halfSpace1 Dq_rHalf1_lt_top
    zero_lt_one le_rfl zero_lt_one

theorem modelThm34_D : modelThm34.D = 1 := by
  simp [thm34Setting.D, modelThm34, thm34Setting.ofSetting, Dq_rHalf1_eq_one]

theorem modelThm34_T' : modelThm34.T' = 1 :=
  modelThm34.T'_eq_one_of_eq rfl

theorem modelThm34_N : modelThm34.N = 1 :=
  modelThm34.N_eq_one_of_eq rfl

theorem modelThm34_K : modelThm34.K = 1 := by
  rw [modelThm34.K_eq, modelThm34_N, modelThm34_D]
  have h0 : ⌊(1 : ℝ) / 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  rw [h0]
  rfl

theorem modelThm34_η₀ : modelThm34.η₀ = 1 / 2 := by
  rw [modelThm34.η₀_eq]
  change min ((1 : ℝ) / 2) 1 = 1 / 2
  exact min_eq_left (by norm_num)

theorem modelThm34_frontier :
    frontier halfSpace1 ∩ Set.univ = {z ∈ (Set.univ : Set (Cn 1)) | rHalf1 z = 0} :=
  modelThm34.frontier_inter_U₀

theorem modelThm34_bounds :
    1 ≤ modelThm34.N ∧
    modelThm34.T' < (modelThm34.N : ℝ) + 1 ∧
    2 * modelThm34.N ≤ 2 * modelThm34.K ∧
    modelThm34.D < (2 * modelThm34.K : ℝ) + 1 ∧
    (2 * modelThm34.N : ℝ) + modelThm34.η₀ ≤ 2 * modelThm34.T' + modelThm34.ε :=
  ⟨modelThm34.one_le_N_of_eq rfl,
   modelThm34.T'_lt_N_add_one,
   modelThm34.two_mul_N_le_two_mul_K,
   modelThm34.D_lt_two_mul_K_add_one,
   modelThm34.two_mul_N_add_η₀_le⟩

/-- Nonzero boundary point `z₁ = i e₀ ∈ bΩ₁` (`2 Re(i) = 0`), translated to `0` via
`thm34Setting.translate`. -/
theorem setting_halfSpace1_at_I :
    setting 1 1 halfSpace1 Set.univ (Complex.I • Cn.e (0 : Fin 1)) rHalf1 where
  hq_pos := le_rfl
  hq_le := le_rfl
  mem_nhd := Set.mem_univ _
  mem_frontier := by
    rw [setting_halfSpace1.isDefiningOn.mem_frontier_iff (Set.mem_univ _)]
    simp [rHalf1_apply, Cn.e]
  isDefiningOn := setting_halfSpace1.isDefiningOn

theorem Dq_rHalf1_at_I : Catlin.C87.Dq rHalf1 (Complex.I • Cn.e (0 : Fin 1)) 1 = 1 := by
  have hshift : shiftedDefining rHalf1 (Complex.I • Cn.e (0 : Fin 1)) = rHalf1 := by
    funext z
    simp [shiftedDefining, rHalf1_apply, Cn.e]
  rw [Catlin.C87.Dq_eq_Dq_shiftedDefining, hshift, Dq_rHalf1_eq_one]

theorem translate_D_eq_one :
    (thm34Setting.translate setting_halfSpace1_at_I
      (by rw [Dq_rHalf1_at_I]; exact ENNReal.one_lt_top)
      zero_lt_one le_rfl zero_lt_one).D = 1 := by
  simp [Dq_rHalf1_at_I]

/-! ## 2. Exponent bundle `TNotation` (`c87:conv:W6-T-notation`) -/

theorem modelThm34_TNotation_vals :
    modelThm34.T₀ = 3 ∧ modelThm34.T = 4 ∧ modelThm34.ε₀ = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · change thm34T0 1 1 modelThm34.D = 3
    exact thm34T0_self 1 _
  · change thm34T 1 1 modelThm34.D = 4
    simp
  · change thm34Eps0 1 1 modelThm34.D = 1
    exact thm34Eps0_self 1 _

/-- Fractional `T' = 3 / 2` (`n = 2, q = 1, D = 3`): `N = 1`, `T₀ = 4 = 2N + 2`, `T = 6`, `ε₀ = 1`. -/
noncomputable def tnFrac21 : TNotation 2 1 where
  D := 3
  D_nonneg := by norm_num

theorem tnFrac21_vals :
    tnFrac21.T' = 3 / 2 ∧ tnFrac21.N = 1 ∧ tnFrac21.T₀ = 4 ∧ tnFrac21.T = 6 ∧
    tnFrac21.ε₀ = 1 := by
  have hT' : tnFrac21.T' = 3 / 2 := by
    rw [tnFrac21.T'_eq]
    dsimp [tnFrac21]
    norm_num
  have hN : tnFrac21.N = 1 := by
    rw [tnFrac21.N_eq, hT']
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hT0 : tnFrac21.T₀ = 4 := by
    rw [tnFrac21.T₀_eq, hT']
    have h4 : (2 : ℝ) * (3 / 2) + 1 = ((4 : ℕ) : ℝ) := by norm_num
    rw [h4, Nat.floor_natCast]
  have hT : tnFrac21.T = 6 := by
    rw [tnFrac21.T_eq, hT0]
  have hε0 : tnFrac21.ε₀ = 1 := by
    rw [tnFrac21.ε₀_eq, hT0, hT']
    norm_num
  exact ⟨hT', hN, hT0, hT, hε0⟩

/-- Strict interior slack `ε₀ = 7 / 8 ∈ (0, 1)` (`n = 3, q = 1, D = 5 / 2`, `T' = 25 / 16`). -/
noncomputable def tnFrac31 : TNotation 3 1 where
  D := 5 / 2
  D_nonneg := by norm_num

theorem tnFrac31_vals :
    tnFrac31.T' = 25 / 16 ∧ tnFrac31.N = 1 ∧ tnFrac31.T₀ = 4 ∧ tnFrac31.T = 7 ∧
    tnFrac31.ε₀ = 7 / 8 ∧ tnFrac31.ε₀ < 1 := by
  have hT' : tnFrac31.T' = 25 / 16 := by
    rw [tnFrac31.T'_eq]
    dsimp [tnFrac31]
    norm_num
  have hN : tnFrac31.N = 1 := by
    rw [tnFrac31.N_eq, hT']
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hT0 : tnFrac31.T₀ = 4 := by
    rw [tnFrac31.T₀_eq, hT']
    exact (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩
  have hT : tnFrac31.T = 7 := by
    rw [tnFrac31.T_eq, hT0]
  have hε0 : tnFrac31.ε₀ = 7 / 8 := by
    rw [tnFrac31.ε₀_eq, hT0, hT']
    norm_num
  exact ⟨hT', hN, hT0, hT, hε0, by linarith⟩

theorem sanity_withEps0_rHalf1 :
    2 * (thm34Setting.withEps0 setting_halfSpace1 Dq_rHalf1_lt_top le_rfl zero_lt_one).T' +
      (thm34Setting.withEps0 setting_halfSpace1 Dq_rHalf1_lt_top le_rfl zero_lt_one).ε = 3 := by
  rw [thm34Setting.two_mul_T'_add_ε_withEps0]
  change ((thm34T0 1 1 (Catlin.C87.Dq rHalf1 0 1).toReal : ℕ) : ℝ) = 3
  rw [thm34T0_self]
  norm_num

/-! ## 3. Jacobian minors and `badSequence` (`c87:def:W6-bad-sequence`) -/

/-- `id : ℂ¹ → ℂ¹` has `1 × 1` Jacobian minor `1`. -/
theorem hasJacMinorGe_id1 : hasJacMinorGe (id : Cn 1 → Cn 1) 0 1 := by
  rw [hasJacMinorGe_self_iff]
  have hid : DifferentiableAt ℂ (id : Cn 1 → Cn 1) 0 := differentiableAt_id
  have hf : fderiv ℂ (id : Cn 1 → Cn 1) 0 = ContinuousLinearMap.id ℂ (Cn 1) :=
    (ContinuousLinearMap.id ℂ (Cn 1)).hasFDerivAt (x := (0 : Cn 1)) |>.fderiv
  rw [← clmMatrix_fderiv_eq_holJacMatrix hid, hf, clmMatrix_id]
  simp

/-- Tangential embedding `ζ ↦ (0, ζ) : ℂ¹ → ℂ²` has `1 × 1` minor `1` on row `1`. -/
noncomputable def tanEmbed12 : Cn 1 → Cn 2 :=
  fun x => (x 0) • Cn.e (1 : Fin 2)

theorem hasJacMinorGe_tanEmbed12 : hasJacMinorGe tanEmbed12 0 1 := by
  let L : Cn 1 →L[ℂ] Cn 2 :=
    (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Cn.e (1 : Fin 2))).comp
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1))
  have hL_eq : tanEmbed12 = ⇑L := rfl
  have hf : fderiv ℂ tanEmbed12 0 = L := by
    rw [hL_eq]
    exact L.hasFDerivAt.fderiv
  have hjac : holJacMatrix tanEmbed12 0 = clmMatrix L := by
    rw [← clmMatrix_fderiv_eq_holJacMatrix (hL_eq ▸ L.differentiableAt), hf]
  refine ⟨fun _ => (1 : Fin 2), fun a b hab => by fin_cases a; fin_cases b; exact False.elim (lt_irrefl _ hab), ?_⟩
  rw [hjac, Matrix.det_fin_one]
  simp [clmMatrix, L, Cn.e]

/-- Swapped embedding `(x₀, x₁) ↦ (0, x₁, x₀) : ℂ² → ℂ³` tested via `hasJacMinorGe_iff_exists_submatrix`. -/
noncomputable def swapEmbed23 : Cn 2 → Cn 3 :=
  fun x => (x 1) • Cn.e (1 : Fin 3) + (x 0) • Cn.e (2 : Fin 3)

theorem hasJacMinorGe_swapEmbed23 : hasJacMinorGe swapEmbed23 0 1 := by
  rw [hasJacMinorGe_iff_exists_submatrix zero_lt_one]
  let L : Cn 2 →L[ℂ] Cn 3 :=
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Cn.e (1 : Fin 3))).comp
      (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))) +
    ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Cn.e (2 : Fin 3))).comp
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)))
  have hL_eq : swapEmbed23 = ⇑L := rfl
  have hjac : holJacMatrix swapEmbed23 0 = clmMatrix L := by
    rw [← clmMatrix_fderiv_eq_holJacMatrix (hL_eq ▸ L.differentiableAt),
      show fderiv ℂ swapEmbed23 0 = L from hL_eq ▸ L.hasFDerivAt.fderiv]
  refine ⟨![2, 1], ?_⟩
  have hsub : (holJacMatrix swapEmbed23 0).submatrix ![2, 1] id = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hjac]
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [clmMatrix, L, Cn.e]
  rw [hsub, Matrix.det_one, norm_one]

/-- Simultaneous satisfiability of the first 6 fields of `badSequence` on `modelThm34` by
`σ_k = 1 / (k + 2)` and `g_k = id : ℂ¹ → ℂ¹`. -/
theorem first_six_clauses_satisfiable (k : ℕ) :
    let σk : ℝ := 1 / ((k : ℝ) + 2)
    σk ∈ Set.Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)) ∧
    DifferentiableOn ℂ (id : Cn 1 → Cn 1) (Metric.ball (0 : Cn 1) σk) ∧
    Set.MapsTo (id : Cn 1 → Cn 1) (Metric.ball (0 : Cn 1) σk)
      (Metric.ball (0 : Cn 1) (1 / ((k : ℝ) + 1)) ∩ modelThm34.U₀) ∧
    (∀ x ∈ Metric.ball (0 : Cn 1) σk, ‖fderiv ℂ (id : Cn 1 → Cn 1) x‖ ≤ modelThm34.C₀) ∧
    hasJacMinorGe (id : Cn 1 → Cn 1) 0 modelThm34.c₀ ∧
    BddAbove ((fun x : Cn 1 => |modelThm34.r x|) '' Metric.ball (0 : Cn 1) σk) := by
  intro σk
  have hinv_le : σk ≤ 1 / ((k : ℝ) + 1) :=
    one_div_le_one_div_of_le (by positivity) (by linarith [k.cast_nonneg (α := ℝ)])
  refine ⟨⟨by positivity, hinv_le⟩, differentiableOn_id, ?_, ?_, hasJacMinorGe_id1, ?_⟩
  · intro x hx
    exact ⟨Metric.ball_subset_ball hinv_le hx, Set.mem_univ x⟩
  · intro x _
    have hf : fderiv ℂ (id : Cn 1 → Cn 1) x = ContinuousLinearMap.id ℂ (Cn 1) :=
      (ContinuousLinearMap.id ℂ (Cn 1)).hasFDerivAt.fderiv
    rw [hf]
    exact le_trans (ContinuousLinearMap.norm_id_le) modelThm34.one_le_C₀
  · refine ⟨2 * σk, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_norm : ‖x‖ < σk := by simpa [mem_ball_zero_iff] using hx
    have hx0 : |((x 0).re)| ≤ ‖x‖ :=
      le_trans (Complex.abs_re_le_norm (x 0)) (PiLp.norm_apply_le x 0)
    change |2 * (x 0).re| ≤ 2 * σk
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith

/-- End-to-end verification that **no** `badSequence` exists on `modelThm34Unit` (`halfSpace1` in
`ℂ¹`), proving the `(n, q) = (1, 1)` case of Theorem 3.4 unconditionally and confirming that all
clauses of `badSequence` interact non-vacuously without any degenerate/junk witness. -/
theorem not_exists_badSequence_modelThm34Unit :
    ¬ ∃ (σ : ℕ → ℝ) (g : ℕ → Cn 1 → Cn 1), badSequence modelThm34Unit σ g := by
  rintro ⟨σ, g, h⟩
  let σ₀ : ℝ := σ 0
  let g₀ : Cn 1 → Cn 1 := g 0
  have hσ₀_pos : 0 < σ₀ := h.σ_pos 0
  have hσ₀_le : σ₀ ≤ 1 := h.σ_le_one 0
  let emb : ℂ →L[ℂ] Cn 1 :=
    ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Cn.e (0 : Fin 1))
  let proj0 : Cn 1 →L[ℂ] ℂ :=
    EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)
  have he0_norm : ‖(Cn.e (0 : Fin 1) : Cn 1)‖ = 1 := by
    rw [PiLp.norm_eq_of_L2]
    simp [Cn.e]
  have hemb_norm : ∀ ζ : ℂ, ‖emb ζ‖ = ‖ζ‖ := by
    intro ζ
    change ‖ζ • Cn.e (0 : Fin 1)‖ = ‖ζ‖
    rw [norm_smul, he0_norm, mul_one]
  let D : Set ℂ := Metric.ball (0 : ℂ) σ₀
  have hmaps_emb : Set.MapsTo emb D (Metric.ball (0 : Cn 1) σ₀) := by
    intro ζ hζ
    rw [mem_ball_zero_iff, hemb_norm]
    simpa [D, mem_ball_zero_iff] using hζ
  let f : ℂ → ℂ := fun ζ => proj0 (g₀ (emb ζ))
  have hf_hasDeriv : ∀ ζ ∈ D,
      HasDerivAt f (proj0 (fderiv ℂ g₀ (emb ζ) (Cn.e 0))) ζ := by
    intro ζ hζ
    have hg_at : DifferentiableAt ℂ g₀ (emb ζ) := h.differentiableAt 0 (hmaps_emb hζ)
    have h1 := emb.hasDerivAt (x := ζ)
    have hemb1 : emb 1 = Cn.e (0 : Fin 1) := by simp [emb]
    rw [hemb1] at h1
    have h2 := hg_at.hasFDerivAt.comp_hasDerivAt ζ h1
    exact proj0.hasFDerivAt.comp_hasDerivAt ζ h2
  have hf_diff : DifferentiableOn ℂ f D :=
    fun ζ hζ => (hf_hasDeriv ζ hζ).differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ ζ ∈ D, deriv f ζ = (fderiv ℂ g₀ (emb ζ) (Cn.e 0)) 0 :=
    fun ζ hζ => (hf_hasDeriv ζ hζ).deriv
  have hderiv_norm_le : ∀ ζ ∈ D, ‖deriv f ζ‖ ≤ 1 := by
    intro ζ hζ
    rw [hderiv_eq ζ hζ]
    have hcoord : ‖(fderiv ℂ g₀ (emb ζ) (Cn.e 0)) 0‖ ≤ ‖fderiv ℂ g₀ (emb ζ) (Cn.e 0)‖ :=
      PiLp.norm_apply_le _ 0
    have hop : ‖fderiv ℂ g₀ (emb ζ) (Cn.e 0)‖ ≤ ‖fderiv ℂ g₀ (emb ζ)‖ * ‖Cn.e (0 : Fin 1)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    have hC0 : ‖fderiv ℂ g₀ (emb ζ)‖ ≤ 1 := h.norm_fderiv_le 0 (emb ζ) (hmaps_emb hζ)
    rw [he0_norm, mul_one] at hop
    exact le_trans hcoord (le_trans hop hC0)
  have h0_mem : (0 : ℂ) ∈ D := Metric.mem_ball_self hσ₀_pos
  have hderiv0_ge : 1 ≤ ‖deriv f 0‖ := by
    have hmin := (hasJacMinorGe_self_iff g₀ 0 1).mp (h.minor_ge 0)
    rw [← clmMatrix_fderiv_eq_holJacMatrix (h.differentiableAt_zero 0), Matrix.det_fin_one,
      clmMatrix_apply] at hmin
    have h0_eq : deriv f 0 = (fderiv ℂ g₀ 0 (Cn.e 0)) 0 := by
      simpa [emb] using hderiv_eq 0 h0_mem
    rwa [← h0_eq] at hmin
  have hderiv0_norm : ‖deriv f 0‖ = 1 :=
    le_antisymm (hderiv_norm_le 0 h0_mem) hderiv0_ge
  have hderiv_holo : DifferentiableOn ℂ (deriv f) D :=
    (hf_diff.analyticOnNhd Metric.isOpen_ball).deriv.differentiableOn
  have hmax : IsMaxOn (norm ∘ deriv f) D 0 := by
    intro ζ hζ
    simp only [Function.comp_apply, hderiv0_norm]
    exact hderiv_norm_le ζ hζ
  have hconst_deriv : Set.EqOn (deriv f) (Function.const ℂ (deriv f 0)) D :=
    Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) σ₀).isPreconnected
      Metric.isOpen_ball hderiv_holo h0_mem hmax
  set a : ℂ := deriv f 0
  let hLin : ℂ → ℂ := fun ζ => f ζ - a * ζ
  have hhLin_deriv : ∀ ζ ∈ D, HasDerivAt hLin (deriv f ζ - a) ζ := by
    intro ζ hζ
    have hdf : HasDerivAt f (deriv f ζ) ζ := (hf_hasDeriv ζ hζ).differentiableAt.hasDerivAt
    have hda : HasDerivAt (fun y : ℂ => a * y) a ζ :=
      ((hasDerivAt_id ζ).const_mul a).congr_deriv (mul_one a)
    exact hdf.sub hda
  have hhLin_fderiv : ∀ ζ ∈ D, fderivWithin ℝ hLin D ζ = 0 := by
    intro ζ hζ
    have hd_sub := hhLin_deriv ζ hζ
    have hd0 : HasDerivAt hLin 0 ζ := by
      have heq : deriv f ζ = a := hconst_deriv hζ
      simpa [heq] using hd_sub
    have hf0 : fderiv ℝ hLin ζ = 0 := by
      have hfd := (hd0.hasFDerivAt.restrictScalars ℝ).fderiv
      rw [hfd]
      ext v
      simp
    rw [fderivWithin_eq_fderiv (Metric.isOpen_ball.uniqueDiffWithinAt hζ)
      (hd0.differentiableAt.restrictScalars ℝ), hf0]
  have hhLin_diffOn : DifferentiableOn ℝ hLin D :=
    fun ζ hζ => ((hhLin_deriv ζ hζ).differentiableAt.restrictScalars ℝ).differentiableWithinAt
  have hf_linear : ∀ ζ ∈ D, f ζ = f 0 + a * ζ := by
    intro ζ hζ
    have heq := Convex.is_const_of_fderivWithin_eq_zero (convex_ball (0 : ℂ) σ₀) hhLin_diffOn
      hhLin_fderiv hζ h0_mem
    dsimp [hLin] at heq
    linear_combination heq
  let ζp : ℂ := ((σ₀ / 2 : ℝ) : ℂ) * conj a
  have ha_norm : ‖a‖ = 1 := hderiv0_norm
  have hζp_norm : ‖ζp‖ = σ₀ / 2 := by
    simp only [ζp, norm_mul, Complex.norm_real, RCLike.norm_conj, ha_norm, mul_one,
      Real.norm_eq_abs, abs_of_pos (half_pos hσ₀_pos)]
  have hζp_mem : ζp ∈ D := by
    rw [mem_ball_zero_iff, hζp_norm]
    exact half_lt_self hσ₀_pos
  have hζm_mem : -ζp ∈ D := by
    rw [mem_ball_zero_iff, norm_neg, hζp_norm]
    exact half_lt_self hσ₀_pos
  have haζp : a * ζp = ((σ₀ / 2 : ℝ) : ℂ) := by
    have hmul : a * conj a = 1 := by
      rw [Complex.mul_conj', ha_norm]
      simp
    calc a * ζp = ((σ₀ / 2 : ℝ) : ℂ) * (a * conj a) := by dsimp [ζp]; ring
      _ = ((σ₀ / 2 : ℝ) : ℂ) := by rw [hmul, mul_one]
  have hr_pos : modelThm34Unit.r (g₀ (emb ζp)) = 2 * (f 0).re + σ₀ := by
    have hval : f ζp = f 0 + ((σ₀ / 2 : ℝ) : ℂ) := by rw [hf_linear ζp hζp_mem, haζp]
    change 2 * (f ζp).re = 2 * (f 0).re + σ₀
    rw [hval, Complex.add_re, Complex.ofReal_re]
    ring
  have hr_neg : modelThm34Unit.r (g₀ (emb (-ζp))) = 2 * (f 0).re - σ₀ := by
    have hval : f (-ζp) = f 0 - ((σ₀ / 2 : ℝ) : ℂ) := by
      rw [hf_linear (-ζp) hζm_mem, mul_neg, haζp, sub_eq_add_neg]
    change 2 * (f (-ζp)).re = 2 * (f 0).re - σ₀
    rw [hval, Complex.sub_re, Complex.ofReal_re]
    ring
  have hexp : 2 * modelThm34Unit.T' + modelThm34Unit.ε = ((3 : ℕ) : ℝ) := by
    rw [modelThm34Unit.T'_eq_one_of_eq rfl]
    change (2 : ℝ) * 1 + 1 = ((3 : ℕ) : ℝ)
    norm_num
  have hb_pos : |2 * (f 0).re + σ₀| < σ₀ ^ 3 := by
    have hlt := h.abs_r_lt 0 (hmaps_emb hζp_mem)
    rw [hr_pos, hexp, Real.rpow_natCast] at hlt
    simpa using hlt
  have hb_neg : |2 * (f 0).re - σ₀| < σ₀ ^ 3 := by
    have hlt := h.abs_r_lt 0 (hmaps_emb hζm_mem)
    rw [hr_neg, hexp, Real.rpow_natCast] at hlt
    simpa using hlt
  have htri : 2 * σ₀ ≤ |2 * (f 0).re + σ₀| + |2 * (f 0).re - σ₀| := by
    have h1 := abs_sub_le (2 * (f 0).re + σ₀) 0 (2 * (f 0).re - σ₀)
    have hsub : (2 * (f 0).re + σ₀) - (2 * (f 0).re - σ₀) = 2 * σ₀ := by ring
    rw [hsub, abs_of_pos (by linarith), sub_zero, zero_sub, abs_neg] at h1
    exact h1
  have hpow : σ₀ ^ 3 ≤ σ₀ := by
    calc σ₀ ^ 3 = σ₀ * σ₀ ^ 2 := by ring
      _ ≤ σ₀ * 1 := mul_le_mul_of_nonneg_left (sq_le_one_iff₀ hσ₀_pos.le |>.mpr hσ₀_le) hσ₀_pos.le
      _ = σ₀ := mul_one σ₀
  linarith

end Catlin.Sanity.W6c

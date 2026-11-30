import Catlin.Sanity.W7ba
import Catlin.Sanity.W7bb
import Catlin.C87.W7bc.Tower
import Catlin.C87.W7bc.ConstantOrder

/-!
# Catlin.Sanity.W7bc

Non-vacuity and API sanity suite for the 2 definition/convention nodes of Chapter `W7bc`
(Catlin 1987, §8: semicontinuity via boundary-system towers):

1. **Generation radii, tail translations, and upper-triangular inverses (`Tower.lean`)**:
   evaluates `towerRg`, `towerSg`, and `towerImgRadius` across generations, constructs a nonlinear
   upper-triangular polynomial automorphism of `ℂ²` with non-trivial coordinate translation, and
   verifies `IsUpperTriangularMap.inv_of_bihol` and `IsTailTranslationFrom.inv_of_rightInv`.
2. **One-step bridge `thm73Setting.toTowerLink` (`Tower.lean`)**:
   applies `thm73Setting.toTowerLink` to `W7bb.siegelThm73Setting`, producing concrete `(TW2)`,
   `(TW3)`, and `(TW4)` link witnesses.
3. **Unconditional multi-generation `Tower` witnesses (`c87:aux:W7b-tower`, `Catlin.C87.W7b.Tower`)**:
   * `siegelTowerGen0`: unconditional generation-`0` tower at `z₀ = 0` on `P_2` (`R_0 = 2, S_0 = 4`)
     for the Siegel hypersurface `r(z_1, z_2) = 2 Re z_1 + ‖z_2‖²` (`n = 2, q = 1, d = 2, Λ_2 = [1, 2]`),
     verifying `initRank = 0`, `topRank = 1`, `topSys_Λ`, `seqPlus_Λ_d_lt_Λ_next`,
     `delta_seqPlus_top_le_pow_γ`, `rpow_γ_le_delta_seqPlus`, `lift_step_eq`, and `rank_mono`.
   * `siegelTowerGen1`: unconditional generation-`1` tower on `P_{R_1}` (`R_1 < R_0, S_1 < S_0`) at a
     shifted boundary point `z' = (i τ, 0) ≠ 0` (`τ > 0`) with genuinely non-identity two-sided
     transition factors `Θ_L ≠ id` and `Θ_R ≠ id`, plus `Tower.mono_gen`.
4. **Full Stages 1–8 `constantOrder` pipeline (`c87:aux:W7b-order`, `Catlin.C87.W7b.constantOrder`)**:
   * Defines a strictly growing `Stage4Ops` (`growingStage4Ops`: `F73` triples upper bounds and scales
     lower bounds by `1/8`, `Fren` doubles upper bounds and halves lower bounds) and verifies output-package closure:
     every `K ∈ frakK` satisfies both `K.Dominates KStarAll` and `(F73 K).Dominates KStarAll`, while
     `¬ (F73 KStarAll).Dominates KStarAll`.
   * Constructs `siegelStage3` on `U₀ = Metric.ball (0 : Cn 2) 2` for `siegelR` with Heisenberg shear
     `initShearPoly` (including kernel-proved degree bound `h_initShear_deg`) and proves initial-system
     soundness `IsInitialStage4At` and `IsInitialStage4` unconditionally (`0` extra hypotheses).
   * Exercises `ConstantOrderUpToStage6.ofInterfaceW7a`, `ConstantOrderUpToStage6.exists_thm73_step`,
     `ConstantOrderUpToStage6.toConstantOrder`, Stage-7 monotonic transfer lemmas, and the kernel-proved
     Stage-8 conclusion bundle `ord.stage8Concl : ord.Stage8Concl`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal
open Catlin Catlin.C87 Catlin.C87.W7b

namespace Catlin.Sanity.W7bc

/-! ## 1. Generation radii, tail translations, and upper-triangular inverses -/

theorem sanity_radii_checks :
    towerRg 5 0 = 2 ∧
    towerSg 5 0 = 4 ∧
    towerImgRadius 5 0 = 1 / 2 ∧
    towerRg 5 1 = 11 / 6 ∧
    towerSg 5 1 = 23 / 6 ∧
    towerImgRadius 5 1 = 7 / 12 ∧
    towerRg 5 1 < towerRg 5 0 ∧
    towerSg 5 1 < towerSg 5 0 ∧
    towerImgRadius 5 0 < towerImgRadius 5 1 ∧
    towerRg 5 5 ∈ Set.Ioc (1 : ℝ) 2 ∧
    towerSg 5 5 ∈ Set.Ioc (3 : ℝ) 4 ∧
    towerImgRadius 5 5 < 1 := by
  refine ⟨towerRg_zero 5, towerSg_zero 5, towerImgRadius_zero 5, ?_, ?_, ?_, ?_, ?_, ?_,
    towerRg_mem_Ioc le_rfl, towerSg_mem_Ioc le_rfl, towerImgRadius_lt_one le_rfl⟩
  all_goals norm_num [towerRg, towerSg, towerImgRadius]

/-- Nonlinear upper-triangular polynomial automorphism `(z_1 + z_2², z_2 + 3)` on `ℂ²`. -/
noncomputable def upperTransMap (z : Cn 2) : Cn 2 :=
  Cn.mk ![z 0 + (z 1) ^ 2, z 1 + 3]

/-- Explicit polynomial inverse `(w_1 - (w_2 - 3)², w_2 - 3)` of `upperTransMap`. -/
noncomputable def upperTransMapInv (w : Cn 2) : Cn 2 :=
  Cn.mk ![w 0 - (w 1 - 3) ^ 2, w 1 - 3]

theorem upperTransMap_checks :
    IsPolyAutomorphism upperTransMap ∧
    IsUpperTriangularMap upperTransMap ∧
    IsUpperTriangularMap upperTransMapInv ∧
    (∀ (m : Fin 2) (w : Cn 2), dz m (fun u => upperTransMapInv u m) w ≠ 0) ∧
    IsTailTranslationFrom 1 upperTransMap ∧
    IsTailTranslationFrom 1 upperTransMapInv := by
  have hpoly : IsHolPolyMap upperTransMap := fun i => by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have heq : (fun z : Cn 2 => upperTransMap z 0) = fun z => z 0 + (z 1) ^ 2 := by
        funext z; simp [upperTransMap]
      rw [heq]
      exact (isHolPolyFn_coord 0).add_fn ((isHolPolyFn_coord 1).pow 2)
    · have heq : (fun z : Cn 2 => upperTransMap z 1) = fun z => z 1 + 3 := by
        funext z; simp [upperTransMap]
      rw [heq]
      exact (isHolPolyFn_coord 1).add_fn (isHolPolyFn_const 3)
  have hpolyInv : IsHolPolyMap upperTransMapInv := fun i => by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have heq : (fun w : Cn 2 => upperTransMapInv w 0) = fun w => w 0 - (w 1 - 3) ^ 2 := by
        funext w; simp [upperTransMapInv]
      rw [heq]
      exact (isHolPolyFn_coord 0).sub_fn (((isHolPolyFn_coord 1).sub_fn (isHolPolyFn_const 3)).pow 2)
    · have heq : (fun w : Cn 2 => upperTransMapInv w 1) = fun w => w 1 - 3 := by
        funext w; simp [upperTransMapInv]
      rw [heq]
      exact (isHolPolyFn_coord 1).sub_fn (isHolPolyFn_const 3)
  have hL : Function.LeftInverse upperTransMapInv upperTransMap := fun z => by
    apply Cn.ext; intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [upperTransMap, upperTransMapInv]
  have hR : Function.RightInverse upperTransMapInv upperTransMap := fun w => by
    apply Cn.ext; intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [upperTransMap, upperTransMapInv]
  have hup : IsUpperTriangularMap upperTransMap := fun i z w hzw => by
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [upperTransMap, hzw 0 le_rfl, hzw 1 (by decide)]
    · simp [upperTransMap, hzw 1 le_rfl]
  have htr : IsTailTranslationFrom 1 upperTransMap := fun m hm => by
    have hm1 : m = 1 := Fin.ext (by omega)
    subst hm1
    exact ⟨3, fun z => by simp [upperTransMap]⟩
  have hinv := hup.inv_of_bihol hpoly.differentiable hpolyInv.differentiable hR
  exact ⟨IsPolyAutomorphism.of_inv hpoly hpolyInv hL hR, hup, hinv.1, hinv.2, htr,
    htr.inv_of_rightInv hR⟩

/-! ## 2. Bridge `thm73Setting.toTowerLink` on `W7bb.siegelThm73Setting` -/

theorem sanity_thm73Setting_toTowerLink :
    let st := W7bb.siegelThm73Setting
    let S := W7a1.siegelStanding
    ∃ C_E_test : ℝ,
      IsTowerLinkTW2 10 S.T 0 1 1 C_E_test st.κ W7a1.siegelSysRank0.toOnROne.Λ
        W7a1.siegelSysRank0.toOnROne.ψ st.ψNext st.E st.E st.EInv
        _root_.id _root_.id _root_.id _root_.id st.γ st.κ ∧
      IsTowerLinkTW3 2 0 1 W7a1.siegelSysRank0.toOnROne.Λ
        W7a1.siegelSysRank0.toOnROne.rSys st.rHat W7a1.siegelSysRank0.toOnROne.κ
        st.PiNext st.E st.γ st.κ ∧
      IsTowerLinkTW4 S W7a1.siegelSysRank0.toOnROne.Λ st.lam_next st.lam_succ st.γ := by
  intro st S
  have hrp_pos : 0 < Real.rpow st.γ (1 / (S.T : ℝ)) := Real.rpow_pos_of_pos st.γ_pos _
  refine ⟨max 1 (CTnorm S.T (closedPolydiscR 2 4) st.E / Real.rpow st.γ (1 / (S.T : ℝ))), ?_⟩
  refine st.toTowerLink 10 0 zero_le_one ?_ le_rfl
  calc CTnorm S.T (closedPolydiscR 2 4) st.E
      = (CTnorm S.T (closedPolydiscR 2 4) st.E / Real.rpow st.γ (1 / (S.T : ℝ))) *
          Real.rpow st.γ (1 / (S.T : ℝ)) := (div_mul_cancel₀ _ hrp_pos.ne').symm
    _ ≤ max 1 (CTnorm S.T (closedPolydiscR 2 4) st.E / Real.rpow st.γ (1 / (S.T : ℝ))) *
          Real.rpow st.γ (1 / (S.T : ℝ)) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hrp_pos.le

/-! ## 3. Unconditional Multi-Generation `Tower` Witnesses (`g = 0` and `g = 1`) -/

section SiegelTowers

private theorem iter_dzDir_zero2 (v : Cn 2) : ∀ m : ℕ, (dzDir v)^[m] (0 : Cn 2 → ℂ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_dzDir_zero2 v m]; funext x; simp [dzDir]

private theorem iter_dzbarDir_zero2 (v : Cn 2) : ∀ m : ℕ, (dzbarDir v)^[m] (0 : Cn 2 → ℂ) = 0
  | 0 => rfl
  | m + 1 => by rw [Function.iterate_succ_apply', iter_dzbarDir_zero2 v m]; funext x; simp [dzbarDir]

private theorem iter_dzDir_const2 (v : Cn 2) (c : ℂ) :
    ∀ m : ℕ, (dzDir v)^[m] (fun _ : Cn 2 => c) =
      if m = 0 then (fun _ : Cn 2 => c) else (0 : Cn 2 → ℂ)
  | 0 => rfl
  | 1 => by simp only [Function.iterate_one, one_ne_zero, ↓reduceIte]; funext x; simp [dzDir]
  | m + 2 => by
      rw [Function.iterate_succ_apply', iter_dzDir_const2 v c (m + 1)]
      simp only [Nat.succ_ne_zero, ↓reduceIte]; funext x; simp [dzDir]

/-- Wirtinger derivative bound on `closedPolydiscR 2 2` for `W7a1.cm1 c a b` with `a ≤ 1, b ≤ 1`. -/
private theorem norm_wirt_cm1_le_closedPolydiscR_two (α β : Fin 2 → ℕ) (c : ℂ) {a b : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) {z : Cn 2} (hz : z ∈ closedPolydiscR 2 2) :
    ‖wirt α β (W7a1.cm1 c a b) z‖ ≤ 4 * ‖c‖ := by
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  have hz1 : ‖z 1‖ ≤ 2 := hz 1
  have hcm_le : ∀ (c' : ℂ) (a' b' : ℕ), ‖c'‖ ≤ ‖c‖ → a' ≤ 1 → b' ≤ 1 →
      ‖W7a1.cm1 c' a' b' z‖ ≤ 4 * ‖c‖ := by
    intro c' a' b' hc' ha' hb'
    simp only [W7a1.cm1, norm_mul, norm_pow, RCLike.norm_conj]
    have hp1 : ‖z 1‖ ^ a' ≤ 2 := by
      rcases (by omega : a' = 0 ∨ a' = 1) with rfl | rfl
      · norm_num
      · simpa using hz1
    have hp2 : ‖z 1‖ ^ b' ≤ 2 := by
      rcases (by omega : b' = 0 ∨ b' = 1) with rfl | rfl
      · norm_num
      · simpa using hz1
    calc ‖c'‖ * ‖z 1‖ ^ a' * ‖z 1‖ ^ b'
        ≤ ‖c‖ * 2 * 2 := by
          have h12 : ‖c'‖ * ‖z 1‖ ^ a' ≤ ‖c‖ * 2 :=
            mul_le_mul hc' hp1 (by positivity) (norm_nonneg c)
          exact mul_le_mul h12 hp2 (by positivity) (by positivity)
      _ = 4 * ‖c‖ := by ring
  have hdzb1 : ∃ (c₁ : ℂ) (b₁ : ℕ),
      (dzbarDir (Cn.e (1 : Fin 2)))^[β 1] (W7a1.cm1 c a b) = W7a1.cm1 c₁ a b₁ ∧
      ‖c₁‖ ≤ ‖c‖ ∧ b₁ ≤ 1 := by
    cases hb1 : β 1 with
    | zero => exact ⟨c, b, rfl, le_rfl, hb⟩
    | succ m =>
      rw [Function.iterate_succ_apply]
      have hd : dzbarDir (Cn.e (1 : Fin 2)) (W7a1.cm1 c a b) = dzbar 1 (W7a1.cm1 c a b) := rfl
      rw [hd, W7a1.dzbar_cm1_one]
      rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
      · simp only [↓reduceIte, W7a1.cm1_zero_coeff, iter_dzbarDir_zero2]
        exact ⟨0, 0, (W7a1.cm1_zero_coeff a 0).symm, by simp, by omega⟩
      · simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_one, mul_one]
        cases m with
        | zero => exact ⟨c, 0, rfl, le_rfl, by omega⟩
        | succ k =>
          rw [Function.iterate_succ_apply]
          have hd2 : dzbarDir (Cn.e (1 : Fin 2)) (W7a1.cm1 c a 0) = dzbar 1 (W7a1.cm1 c a 0) := rfl
          rw [hd2, W7a1.dzbar_cm1_one]
          simp only [↓reduceIte, W7a1.cm1_zero_coeff, iter_dzbarDir_zero2]
          exact ⟨0, 0, (W7a1.cm1_zero_coeff a 0).symm, by simp, by omega⟩
  obtain ⟨c₁, b₁, eq1, hc₁, hb₁⟩ := hdzb1
  have hdzb0 : ∃ (c₂ : ℂ),
      (dzbarDir (Cn.e (0 : Fin 2)))^[β 0] (W7a1.cm1 c₁ a b₁) = W7a1.cm1 c₂ a b₁ ∧
      ‖c₂‖ ≤ ‖c‖ := by
    cases β 0 with
    | zero => exact ⟨c₁, rfl, hc₁⟩
    | succ m =>
      rw [Function.iterate_succ_apply]
      have hd : dzbarDir (Cn.e (0 : Fin 2)) (W7a1.cm1 c₁ a b₁) = dzbar 0 (W7a1.cm1 c₁ a b₁) := rfl
      rw [hd, W7a1.dzbar_cm1_zero, W7a1.cm1_zero_coeff, iter_dzbarDir_zero2]
      exact ⟨0, (W7a1.cm1_zero_coeff a b₁).symm, by simp⟩
  obtain ⟨c₂, eq2, hc₂⟩ := hdzb0
  have hdz1 : ∃ (c₃ : ℂ) (a₁ : ℕ),
      (dzDir (Cn.e (1 : Fin 2)))^[α 1] (W7a1.cm1 c₂ a b₁) = W7a1.cm1 c₃ a₁ b₁ ∧
      ‖c₃‖ ≤ ‖c‖ ∧ a₁ ≤ 1 := by
    cases α 1 with
    | zero => exact ⟨c₂, a, rfl, hc₂, ha⟩
    | succ m =>
      rw [Function.iterate_succ_apply]
      have hd : dzDir (Cn.e (1 : Fin 2)) (W7a1.cm1 c₂ a b₁) = dz 1 (W7a1.cm1 c₂ a b₁) := rfl
      rw [hd, W7a1.dz_cm1_one]
      rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
      · simp only [↓reduceIte, W7a1.cm1_zero_coeff, iter_dzDir_zero2]
        exact ⟨0, 0, (W7a1.cm1_zero_coeff 0 b₁).symm, by simp, by omega⟩
      · simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_one, mul_one]
        cases m with
        | zero => exact ⟨c₂, 0, rfl, hc₂, by omega⟩
        | succ k =>
          rw [Function.iterate_succ_apply]
          have hd2 : dzDir (Cn.e (1 : Fin 2)) (W7a1.cm1 c₂ 0 b₁) = dz 1 (W7a1.cm1 c₂ 0 b₁) := rfl
          rw [hd2, W7a1.dz_cm1_one]
          simp only [↓reduceIte, W7a1.cm1_zero_coeff, iter_dzDir_zero2]
          exact ⟨0, 0, (W7a1.cm1_zero_coeff 0 b₁).symm, by simp, by omega⟩
  obtain ⟨c₃, a₁, eq3, hc₃, ha₁⟩ := hdz1
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil]
  rw [eq1, eq2, eq3]
  cases α 0 with
  | zero => exact hcm_le c₃ a₁ b₁ hc₃ ha₁ hb₁
  | succ m =>
    rw [Function.iterate_succ_apply]
    have hd : dzDir (Cn.e (0 : Fin 2)) (W7a1.cm1 c₃ a₁ b₁) = dz 0 (W7a1.cm1 c₃ a₁ b₁) := rfl
    rw [hd, W7a1.dz_cm1_zero, W7a1.cm1_zero_coeff, iter_dzDir_zero2]
    simp only [Pi.zero_apply, norm_zero]
    positivity

/-- `CTnorm` bound for a constant imaginary shift `fun _ => Cn.mk ![(c : ℂ) * Complex.I, 0]` on
`closedPolydiscR 2 ρ`. -/
private theorem ctnorm_const_imag0_le (T : ℕ) (ρ c : ℝ) :
    CTnorm T (closedPolydiscR 2 ρ) (fun _ : Cn 2 => Cn.mk ![(c : ℂ) * Complex.I, 0]) ≤ |c| := by
  refine CTnorm_le_of_bound (abs_nonneg c) fun i ν _ _ _ => ?_
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil,
    Pi.zero_apply, Function.iterate_zero, id_eq]
  cases ν 1 with
  | zero =>
    rw [Function.iterate_zero, id_eq, iter_dzDir_const2]
    by_cases h0 : ν 0 = 0
    · simp only [h0, ↓reduceIte]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [abs_nonneg c]
    · simp [h0, abs_nonneg c]
  | succ m =>
    rw [iter_dzDir_const2]
    simp only [Nat.succ_ne_zero, ↓reduceIte, iter_dzDir_zero2, Pi.zero_apply, norm_zero]
    exact abs_nonneg c

/-- `CTnorm` bound for a real nonnegative diagonal map `Cn.mk ![d₀ * z 0, d₁ * z 1]` on
`closedPolydiscR 2 ρ` (`1 ≤ ρ`). -/
private theorem ctnorm_diag_le (T : ℕ) {ρ d₀ d₁ : ℝ} (hρ : 1 ≤ ρ) (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    CTnorm T (closedPolydiscR 2 ρ)
      (fun z : Cn 2 => Cn.mk ![(d₀ : ℂ) * z 0, (d₁ : ℂ) * z 1]) ≤ ρ * max d₀ d₁ := by
  have hρ_nn : (0 : ℝ) ≤ ρ := zero_le_one.trans hρ
  have hM : 0 ≤ max d₀ d₁ := le_max_of_le_left hd₀
  have hRHS_nn : 0 ≤ ρ * max d₀ d₁ := mul_nonneg hρ_nn hM
  refine CTnorm_le_of_bound hRHS_nn fun i ν _ z hz => ?_
  let di : ℝ := if i = 0 then d₀ else d₁
  have hdi_nn : 0 ≤ di := by dsimp [di]; split_ifs <;> assumption
  have hdi_le : di ≤ max d₀ d₁ := by
    dsimp [di]; split_ifs with h
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hcoord : (fun w : Cn 2 => (Cn.mk ![(d₀ : ℂ) * w 0, (d₁ : ℂ) * w 1] : Cn 2) i) =
      fun w => (di : ℂ) * w i := by
    funext w
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [di]
  have hdz_lin : ∀ k : Fin 2,
      dzDir (Cn.e k) (fun w : Cn 2 => (di : ℂ) * w i) =
        fun _ => if i = k then (di : ℂ) else 0 := by
    intro k; funext w
    change dz k (fun u : Cn 2 => (di : ℂ) * u i) w = _
    have h1 : HasFDerivAt (fun u : Cn 2 => (di : ℂ) * u i)
        ((di : ℂ) • (EuclideanSpace.proj i : Cn 2 →L[ℂ] ℂ)) w :=
      ((EuclideanSpace.proj i : Cn 2 →L[ℂ] ℂ).hasFDerivAt (x := w)).const_mul (di : ℂ)
    rw [dz, dzDir_of_differentiableAt_complex h1.differentiableAt, h1.fderiv]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> simp
  rw [hcoord]
  have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
  simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil,
    Pi.zero_apply, Function.iterate_zero, id_eq]
  cases ν 1 with
  | zero =>
    rw [Function.iterate_zero, id_eq]
    cases ν 0 with
    | zero =>
      rw [Function.iterate_zero, id_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdi_nn]
      calc di * ‖z i‖ ≤ max d₀ d₁ * ρ := mul_le_mul hdi_le (hz i) (norm_nonneg _) hM
        _ = ρ * max d₀ d₁ := mul_comm _ _
    | succ m =>
      rw [Function.iterate_succ_apply, hdz_lin 0, iter_dzDir_const2]
      by_cases hm : m = 0 <;> by_cases hi : i = 0
      · simp only [hm, hi, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hdi_nn]
        calc di ≤ 1 * max d₀ d₁ := by linarith
          _ ≤ ρ * max d₀ d₁ := mul_le_mul_of_nonneg_right hρ hM
      all_goals
        simp only [hm, hi, ↓reduceIte, Pi.zero_apply, norm_zero]
        exact hRHS_nn
  | succ m =>
    rw [Function.iterate_succ_apply, hdz_lin 1, iter_dzDir_const2]
    by_cases hm : m = 0
    · subst hm
      simp only [↓reduceIte, iter_dzDir_const2]
      by_cases h0 : ν 0 = 0 <;> by_cases hi : i = 1
      · simp only [h0, hi, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg hdi_nn]
        calc di ≤ 1 * max d₀ d₁ := by linarith
          _ ≤ ρ * max d₀ d₁ := mul_le_mul_of_nonneg_right hρ hM
      all_goals
        simp only [h0, hi, ↓reduceIte, Pi.zero_apply, norm_zero]
        exact hRHS_nn
    · simp only [hm, ↓reduceIte, iter_dzDir_zero2, Pi.zero_apply, norm_zero]
      exact hRHS_nn

/-- Constant package `P` (`C_m = 8`, `c_Π = 1 / 8`, `c_piv = 1`) for the Siegel towers. -/
noncomputable def siegelTowerPkg : ConstPackage where
  B := BoundDatum.constUnit 8 (by norm_num)
  hCx := rfl
  c_Pi := 1 / 8
  c_Pi_pos := by norm_num
  c_Pi_le_one := by norm_num
  c_piv := 1
  c_piv_pos := zero_lt_one

/-- Scale `γ_1 := δ([1, T])^{T^{2-1}}` of link `1` on `siegelStanding`. -/
noncomputable def siegelGamma : ℝ :=
  (W7a1.siegelStanding.delta ([1] ++ [(W7a1.siegelStanding.T : ℝ)])) ^
    (W7a1.siegelStanding.T ^ (2 - 1))

/-- Dilation factor `κ_1 := 1 / 8` of link `1`. -/
noncomputable def siegelKappa : ℝ :=
  1 / 8

/-- Combined head scale `γ_1 κ_1`. -/
noncomputable def siegelScale0 : ℝ :=
  siegelGamma * siegelKappa

/-- Combined tangential scale `(γ_1 κ_1)^{1/2}`. -/
noncomputable def siegelScale1 : ℝ :=
  Real.sqrt siegelScale0

private theorem three_le_siegelT : 3 ≤ W7a1.siegelStanding.T := by
  have hTeq := W7a1.siegelStanding.params.T_eq
  have h1 := W7a1.siegelStanding.one_le_T₀
  omega

private theorem siegelGamma_bounds :
    0 < siegelGamma ∧ siegelGamma ≤ 1 / 8 ∧ siegelGamma < 1 := by
  let S := W7a1.siegelStanding
  have hd_pos : 0 < S.delta ([1] ++ [(S.T : ℝ)]) := S.delta_pos _
  have hd_le : S.delta ([1] ++ [(S.T : ℝ)]) ≤ 1 / 2 :=
    deltaScale_le_self S.one_le_T S.δ₀_pos.le S.δ₀_lt_one.le _
  have h3T : 3 ≤ S.T ^ (2 - 1) := by simpa using three_le_siegelT
  have hpos : 0 < siegelGamma := pow_pos hd_pos _
  have hle : siegelGamma ≤ 1 / 8 := by
    calc siegelGamma
        ≤ (S.delta ([1] ++ [(S.T : ℝ)])) ^ 3 :=
          pow_le_pow_of_le_one hd_pos.le (by linarith) h3T
      _ ≤ (1 / 2 : ℝ) ^ 3 := pow_le_pow_left₀ hd_pos.le hd_le 3
      _ = 1 / 8 := by norm_num
  exact ⟨hpos, hle, by linarith⟩

private theorem siegelScale_bounds :
    0 < siegelScale0 ∧ siegelScale0 ≤ 1 / 64 ∧
    0 < siegelScale1 ∧ siegelScale1 ≤ 1 / 8 ∧
    siegelScale0 ≤ siegelScale1 := by
  obtain ⟨hγ_pos, hγ_le, _⟩ := siegelGamma_bounds
  have hs0_pos : 0 < siegelScale0 := mul_pos hγ_pos (by norm_num [siegelKappa])
  have hs0_le : siegelScale0 ≤ 1 / 64 := by
    unfold siegelScale0 siegelKappa
    linarith
  have hs1_pos : 0 < siegelScale1 := Real.sqrt_pos.mpr hs0_pos
  have hs1_le : siegelScale1 ≤ 1 / 8 := by
    unfold siegelScale1
    calc Real.sqrt siegelScale0 ≤ Real.sqrt (1 / 64 : ℝ) := Real.sqrt_le_sqrt hs0_le
      _ = 1 / 8 := by norm_num
  have hs0_le_s1 : siegelScale0 ≤ siegelScale1 := by
    have hsq : siegelScale1 ^ 2 = siegelScale0 := Real.sq_sqrt hs0_pos.le
    nlinarith [hs1_pos, hs1_le]
  exact ⟨hs0_pos, hs0_le, hs1_pos, hs1_le, hs0_le_s1⟩

/-- Anisotropic Heisenberg core automorphism `E_1(z_1, z_2) = (γ_1 κ_1 z_1, (γ_1 κ_1)^{1/2} z_2)`. -/
noncomputable def siegelCoreE (z : Cn 2) : Cn 2 :=
  Cn.mk ![(siegelScale0 : ℂ) * z 0, (siegelScale1 : ℂ) * z 1]

/-- Inverse `E_1⁻¹` of `siegelCoreE`. -/
noncomputable def siegelCoreEInv (w : Cn 2) : Cn 2 :=
  Cn.mk ![(siegelScale0⁻¹ : ℂ) * w 0, (siegelScale1⁻¹ : ℂ) * w 1]

private theorem siegelCoreE_props :
    IsPolyAutomorphism siegelCoreE ∧
    IsPolyAutomorphism siegelCoreEInv ∧
    Function.LeftInverse siegelCoreEInv siegelCoreE ∧
    Function.RightInverse siegelCoreEInv siegelCoreE ∧
    siegelCoreE 0 = 0 ∧
    (∀ z : Cn 2, W7a1.siegelR (siegelCoreE z) = siegelScale0 * W7a1.siegelR z) := by
  obtain ⟨hs0_pos, _, hs1_pos, _, _⟩ := siegelScale_bounds
  have hs0_ne : (siegelScale0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0_pos.ne'
  have hs1_ne : (siegelScale1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs1_pos.ne'
  have hL : Function.LeftInverse siegelCoreEInv siegelCoreE := fun z => by
    apply Cn.ext; intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [siegelCoreE, siegelCoreEInv, inv_mul_cancel_left₀ hs0_ne]
    · simp [siegelCoreE, siegelCoreEInv, inv_mul_cancel_left₀ hs1_ne]
  have hR : Function.RightInverse siegelCoreEInv siegelCoreE := fun w => by
    apply Cn.ext; intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp [siegelCoreE, siegelCoreEInv, mul_inv_cancel_left₀ hs0_ne]
    · simp [siegelCoreE, siegelCoreEInv, mul_inv_cancel_left₀ hs1_ne]
  have hpolyE : IsPolyAutomorphism siegelCoreE := by
    have heq : siegelCoreE = fun z => Cn.mk fun j =>
        (if j = 0 then (siegelScale0 : ℂ) else (siegelScale1 : ℂ)) * z j := by
      funext z; apply Cn.ext; intro j
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [siegelCoreE]
    rw [heq]
    exact IsPolyAutomorphism.diag fun j => by
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hs0_ne, hs1_ne]
  have hpolyEInv : IsPolyAutomorphism siegelCoreEInv :=
    IsPolyAutomorphism.of_inv
      (fun j => by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · have heq : (fun w : Cn 2 => siegelCoreEInv w 0) = fun w => (siegelScale0⁻¹ : ℂ) * w 0 := by
            funext w; simp [siegelCoreEInv]
          rw [heq]; exact (isHolPolyFn_const _).mul_fn (isHolPolyFn_coord 0)
        · have heq : (fun w : Cn 2 => siegelCoreEInv w 1) = fun w => (siegelScale1⁻¹ : ℂ) * w 1 := by
            funext w; simp [siegelCoreEInv]
          rw [heq]; exact (isHolPolyFn_const _).mul_fn (isHolPolyFn_coord 1))
      hpolyE.isHolPolyMap hR hL
  refine ⟨hpolyE, hpolyEInv, hL, hR,
    by apply Cn.ext; intro j; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [siegelCoreE],
    fun z => ?_⟩
  have hsq : siegelScale1 ^ 2 = siegelScale0 := Real.sq_sqrt hs0_pos.le
  have h0 : siegelCoreE z 0 = (siegelScale0 : ℂ) * z 0 := by simp [siegelCoreE]
  have h1 : siegelCoreE z 1 = (siegelScale1 : ℂ) * z 1 := by simp [siegelCoreE]
  simp only [W7a1.siegelR, h0, h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs1_pos.le, mul_pow, hsq]
  ring

/-- Shifted boundary point `z' = (i τ, 0)` (`τ = (1/16) γ_1³ > 0`) on `frontier siegelOmega`. -/
noncomputable def siegelShiftTau : ℝ :=
  (1 / 16) * siegelGamma ^ 3

noncomputable def siegelShiftPt : Cn 2 :=
  Cn.mk ![(siegelShiftTau : ℂ) * Complex.I, 0]

private theorem siegelR_add_imag0 (t : ℝ) (w : Cn 2) :
    W7a1.siegelR (Cn.mk ![(t : ℂ) * Complex.I, 0] + w) = W7a1.siegelR w := by
  simp [W7a1.siegelR]

theorem siegelShiftPt_ne_zero_and_mem_frontier :
    siegelShiftPt ≠ 0 ∧ W7a1.siegelR siegelShiftPt = 0 ∧
    siegelShiftPt ∈ frontier W7a1.siegelOmega := by
  have hτ_pos : 0 < siegelShiftTau :=
    mul_pos (by norm_num) (pow_pos siegelGamma_bounds.1 3)
  have hne : siegelShiftPt ≠ 0 := by
    intro h0
    have hc := congrArg (fun v : Cn 2 => v 0) h0
    simp only [siegelShiftPt, Cn.mk_apply, Matrix.cons_val_zero, PiLp.zero_apply,
      mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false] at hc
    linarith
  have hr0 : W7a1.siegelR siegelShiftPt = 0 := by simp [siegelShiftPt, W7a1.siegelR]
  exact ⟨hne, hr0, (W7a1.isDefiningOn_siegel.mem_frontier_iff (Set.mem_univ _)).mpr hr0⟩

/-- Standing data on the Siegel hypersurface centered at any imaginary shift `(i t, 0)`. -/
noncomputable def siegelStandingAtImag (t : ℝ) : StandingData 2 :=
  { W7a1.siegelStanding with
    z₀' := Cn.mk ![(t : ℂ) * Complex.I, 0]
    z₀'_mem_U₀ := Set.mem_univ _
    z₀'_mem_frontier :=
      (W7a1.isDefiningOn_siegel.mem_frontier_iff (Set.mem_univ _)).mpr
        (by simp [W7a1.siegelR]) }

@[simp] private theorem siegelStandingAtImag_q (t : ℝ) : (siegelStandingAtImag t).q = 1 := rfl
@[simp] private theorem siegelStandingAtImag_T (t : ℝ) :
    (siegelStandingAtImag t).T = W7a1.siegelStanding.T := rfl
@[simp] private theorem siegelStandingAtImag_delta (t : ℝ) :
    (siegelStandingAtImag t).delta = W7a1.siegelStanding.delta := rfl

private theorem siegel_tw4 (t : ℝ) :
    IsTowerLinkTW4 (siegelStandingAtImag t) [1] 2 ((siegelStandingAtImag t).T : ℝ) siegelGamma where
  mem_GammaT := seqPlus_mem_GammaT (singleton_one_mem_GammaPrime _ _ _)
  lam_lt := by exact_mod_cast (by have := three_le_siegelT; omega : 2 < W7a1.siegelStanding.T)
  lam_le_T := le_rfl
  γ_eq := rfl

private theorem dz_imag_add (t : ℝ) (i j : Fin 2) (z : Cn 2) :
    dz j (fun w : Cn 2 => (Cn.mk ![(t : ℂ) * Complex.I, 0] + w) i) z =
      if i = j then 1 else 0 := by
  let pt : Cn 2 := Cn.mk ![(t : ℂ) * Complex.I, 0]
  have h1 : HasFDerivAt (fun w : Cn 2 => (pt + w) i)
      (EuclideanSpace.proj i : Cn 2 →L[ℂ] ℂ) z := by
    simpa using ((EuclideanSpace.proj i : Cn 2 →L[ℂ] ℂ).hasFDerivAt (x := z)).const_add (pt i)
  rw [dz, dzDir_of_differentiableAt_complex h1.differentiableAt, h1.fderiv]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp

private theorem dz_imag_add_coreE (t : ℝ) (i j : Fin 2) (z : Cn 2) :
    dz j (fun w : Cn 2 => (Cn.mk ![(t : ℂ) * Complex.I, 0] + siegelCoreE w) i) z =
      if i = j then (if i = 0 then (siegelScale0 : ℂ) else (siegelScale1 : ℂ)) else 0 := by
  let pt : Cn 2 := Cn.mk ![(t : ℂ) * Complex.I, 0]
  let ci : ℂ := if i = 0 then (siegelScale0 : ℂ) else (siegelScale1 : ℂ)
  have hfn : (fun w : Cn 2 => (pt + siegelCoreE w) i) = fun w => pt i + ci * w i := by
    funext w
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [siegelCoreE, ci]
  have h1 : HasFDerivAt (fun w : Cn 2 => pt i + ci * w i)
      (ci • (EuclideanSpace.proj i : Cn 2 →L[ℂ] ℂ)) z :=
    (((EuclideanSpace.proj i : Cn 2 →L[ℂ] ℂ).hasFDerivAt (x := z)).const_mul ci).const_add (pt i)
  rw [hfn, dz, dzDir_of_differentiableAt_complex h1.differentiableAt, h1.fderiv]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [ci]

/-- Level-`1` (`p = 0, v = 1`) tracked system on `P_R` (`R ∈ [1, 2]`) at `(i t, 0)`. -/
noncomputable def siegelTrackedSys1 (t R : ℝ) (hR : R ∈ Set.Icc (1 : ℝ) 2) :
    Tracked R (siegelStandingAtImag t) siegelTowerPkg 0 1 where
  rSys := fun _ => W7a1.siegelR
  L := fun _ => 0
  hpv := le_rfl
  hvn := by decide
  smooth_r1 := W7a1.contDiff_siegelR.contDiffOn
  smooth_rk := fun _ hk1 hkv => by omega
  smooth_Lk := fun _ hk1 hkv => by omega
  Λ := [1]
  cl_i_len := rfl
  cl_i_mem := singleton_one_mem_GammaPrime _ _ _
  cl_i_two := fun _ _ h1 hp => by omega
  ψ := fun z => Cn.mk ![(t : ℂ) * Complex.I, 0] + z
  ψInv := fun w => w - Cn.mk ![(t : ℂ) * Complex.I, 0]
  κ := 1
  cl_ii_hol_ψ := (differentiable_const _).add differentiable_id
  cl_ii_hol_ψInv := differentiable_id.sub (differentiable_const _)
  cl_ii_leftInv := fun z => add_sub_cancel_left _ z
  cl_ii_rightInv := fun w => add_sub_cancel _ w
  cl_ii_origin := add_zero _
  cl_ii_mapsTo := fun _ _ => Set.mem_univ _
  cl_ii_κ_pos := zero_lt_one
  cl_ii_r1 := fun z _ => by
    change W7a1.siegelR z = (1 : ℝ)⁻¹ *
      W7a1.siegelR (Cn.mk ![(t : ℂ) * Complex.I, 0] + z)
    rw [inv_one, one_mul, siegelR_add_imag0]
  M := fun _ => 1
  cl_iii_a := W7a1.siegelSysRank0.cl_iii_a
  cl_iii_b := fun _ _ => rfl
  cl_iii_c := fun _ _ _ => by simp [siegelTowerPkg]
  cl_iii_d := fun i j z _ => by
    rw [dz_imag_add]
    by_cases h : i = j <;> simp [h, siegelTowerPkg]
  cl_iii_e := fun z _ => by
    have hJ : Catlin.holJacMatrix (fun w : Cn 2 => Cn.mk ![(t : ℂ) * Complex.I, 0] + w) z = 1 := by
      ext i j
      rw [Catlin.holJacMatrix_apply, dz_imag_add, Matrix.one_apply]
    rw [hJ, Matrix.det_one]
    simp [siegelTowerPkg]
  cl_iv := W7a1.siegelSysRank0.cl_iv
  R₁ := fun z => ‖z 1‖ ^ 2
  cl_v_smooth := by
    have hz1 : ContDiff ℝ ∞ (fun z : Cn 2 => z 1) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have heq : (fun z : Cn 2 => ‖z 1‖ ^ 2) = fun z => (z 1 * conj (z 1)).re := by
      funext z
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [heq]
    exact (Complex.reCLM.contDiff.comp
      (hz1.mul (Complex.conjCLE.contDiff.comp hz1))).contDiffOn
  cl_v_zero := W7a1.siegelSysRank0.cl_v_zero
  cl_v_dzero := W7a1.siegelSysRank0.cl_v_dzero
  cl_v_eq := fun z _ => by simp [W7a1.siegelR]
  cl_v_a := W7a1.siegelSysRank0.cl_v_a
  cl_v_b := fun _ hj1 hjp => by omega
  cl_v_c := fun _ _ hj1 hjp => by omega
  cl_v_d := fun α β z hz => by
    have hcplx_eq : (cplx fun w : Cn 2 => ‖w 1‖ ^ 2) = W7a1.cm1 1 1 1 := by
      funext w; simp [cplx, W7a1.cm1, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hz2 : z ∈ closedPolydiscR 2 2 := fun j => (hz j).le.trans hR.2
    rw [hcplx_eq]
    calc ‖wirt α β (W7a1.cm1 1 1 1) z‖ ≤ 4 * ‖(1 : ℂ)‖ :=
          norm_wirt_cm1_le_closedPolydiscR_two α β 1 le_rfl le_rfl hz2
      _ ≤ 8 := by norm_num [siegelTowerPkg]
  Rk := fun _ _ => 0
  cl_vi_smooth := fun _ hk1 hkv => by omega
  cl_vi_eq := fun _ hk1 hkv => by omega
  cl_vi_a := fun _ hk1 hkv => by omega
  cl_vi_b := fun _ hk1 hkv => by omega
  cl_vi_c := fun _ hk1 hkv => by omega
  cl_vii := fun _ _ hk1 hkv => by omega
  cl_viii_levi := fun _ hk1 hkp => by omega
  cl_viii_det := fun _ _ => by simp [siegelTowerPkg]
  cl_ix_tang := fun _ _ hi1 hiv => by omega
  cl_ix_orth := fun _ _ hj1 hjp => by omega
  cl_x := W7a1.siegelSysRank0.cl_x
  w := fun _ => []
  useIm := fun _ => false
  cl_xi_len := fun _ hk1 hkv => by omega
  cl_xi_alpha := fun _ hk1 hkv => by omega
  cl_xi_beta := fun _ hk1 hkv => by omega
  cl_xi_gamma := fun _ hk1 hkv => by omega
  cl_xi_delta := fun _ hk1 hkv => by omega
  cl_xii := fun _ hk1 hkv => by omega
  hR := hR
  hCx := rfl
  mapsTo_closed := fun _ _ => Set.mem_univ _
  record_ge := by
    change (1 / 8 : ℝ) * Real.rpow _ (((1 - 1 : ℕ) : ℝ) * _) ≤ 1
    simp; norm_num
  pivots_ge := fun _ hk1 hkv => by omega

/-- Level-`2` (`p = 1, v = 2`) tracked system on `P_R` (`R ∈ [1, 2]`) at `(i t, 0)`. -/
noncomputable def siegelTrackedSys2 (t R : ℝ) (hR : R ∈ Set.Icc (1 : ℝ) 2) :
    Tracked R (siegelStandingAtImag t) siegelTowerPkg 1 2 where
  rSys := fun _ => W7a1.siegelR
  L := W7a1.siegelLFam
  hpv := le_rfl
  hvn := le_rfl
  smooth_r1 := W7a1.contDiff_siegelR.contDiffOn
  smooth_rk := fun _ hk1 hkv => by omega
  smooth_Lk := fun k hk1 _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    rw [VField.contDiffOn_iff_coeff]
    intro j
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have hz1 : ContDiff ℝ ∞ (fun w : Cn 2 => w 1) :=
        ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
      have heq : (W7a1.siegelLFam 1).coeff 0 = fun w : Cn 2 => -conj (w 1) := by
        funext w; simp [W7a1.siegelLFam, W7a1.siegelL2, VField.coeff]
      rw [heq]; exact (Complex.conjCLE.contDiff.comp hz1).neg.contDiffOn
    · have heq : (W7a1.siegelLFam 1).coeff 1 = fun _ : Cn 2 => (1 : ℂ) := by
        funext w; simp [W7a1.siegelLFam, W7a1.siegelL2, VField.coeff]
      rw [heq]; exact contDiffOn_const
  Λ := [1, 2]
  cl_i_len := rfl
  cl_i_mem := W7a1.siegelSysRank1.cl_i_mem
  cl_i_two := W7a1.siegelSysRank1.cl_i_two
  ψ := fun z => Cn.mk ![(t : ℂ) * Complex.I, 0] + siegelCoreE z
  ψInv := fun w => siegelCoreEInv (w - Cn.mk ![(t : ℂ) * Complex.I, 0])
  κ := siegelScale0
  cl_ii_hol_ψ := (differentiable_const _).add siegelCoreE_props.1.differentiable
  cl_ii_hol_ψInv :=
    siegelCoreE_props.2.1.differentiable.comp (differentiable_id.sub (differentiable_const _))
  cl_ii_leftInv := fun z => by
    change siegelCoreEInv (_ + siegelCoreE z - _) = z
    rw [add_sub_cancel_left, siegelCoreE_props.2.2.1 z]
  cl_ii_rightInv := fun w => by
    change _ + siegelCoreE (siegelCoreEInv (w - _)) = w
    rw [siegelCoreE_props.2.2.2.1 (w - _), add_sub_cancel]
  cl_ii_origin := by
    change Cn.mk ![(t : ℂ) * Complex.I, 0] + siegelCoreE 0 = Cn.mk ![(t : ℂ) * Complex.I, 0]
    rw [siegelCoreE_props.2.2.2.2.1, add_zero]
  cl_ii_mapsTo := fun _ _ => Set.mem_univ _
  cl_ii_κ_pos := siegelScale_bounds.1
  cl_ii_r1 := fun z _ => by
    change W7a1.siegelR z = siegelScale0⁻¹ *
      W7a1.siegelR (Cn.mk ![(t : ℂ) * Complex.I, 0] + siegelCoreE z)
    rw [siegelR_add_imag0, siegelCoreE_props.2.2.2.2.2 z,
      inv_mul_cancel_left₀ siegelScale_bounds.1.ne']
  M := ![siegelScale0, siegelScale1]
  cl_iii_a := by
    let S := W7a1.siegelStanding
    obtain ⟨hγ_pos, hγ_le, hγ_lt⟩ := siegelGamma_bounds
    have hd_le_pow : S.delta (seqPlus S.T [1, 2]) ≤ siegelGamma ^ (S.T ^ 3) :=
      (siegel_tw4 0).delta_le_pow_γ_of_lt ((siegel_tw4 0).seqPlus_lt_of_prefix ⟨[], rfl⟩)
    refine ⟨?_, fun j => ?_⟩
    · have h8_le : 8 ≤ S.T ^ 3 := by
        have h3 := three_le_siegelT
        calc 8 ≤ 3 ^ 3 := by norm_num
          _ ≤ S.T ^ 3 := Nat.pow_le_pow_left h3 3
      have hd_le8 : S.delta (seqPlus S.T [1, 2]) ≤ siegelGamma ^ 8 :=
        hd_le_pow.trans (pow_le_pow_of_le_one hγ_pos.le hγ_lt.le h8_le)
      have hrp_le : Real.rpow (S.delta (seqPlus S.T [1, 2])) (1 / 4) ≤ siegelGamma ^ 2 := by
        have h8eq : Real.rpow (siegelGamma ^ 8) (1 / 4) = siegelGamma ^ 2 := by
          change (siegelGamma ^ 8) ^ (1 / 4 : ℝ) = siegelGamma ^ 2
          rw [← Real.rpow_natCast siegelGamma 8, ← Real.rpow_mul hγ_pos.le]
          have hnum : ((8 : ℕ) : ℝ) * (1 / 4 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
          rw [hnum, Real.rpow_natCast]
        exact (Real.rpow_le_rpow (S.delta_pos _).le hd_le8 (by norm_num)).trans_eq h8eq
      have hsq_le : siegelGamma ^ 2 ≤ siegelScale0 := by
        unfold siegelScale0 siegelKappa
        nlinarith [hγ_pos, hγ_le]
      change Real.rpow (S.delta (seqPlus S.T [1, 2])) (1 / 4) ≤ siegelScale0
      exact hrp_le.trans hsq_le
    · obtain ⟨_, hs0_le, _, hs1_le, _⟩ := siegelScale_bounds
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> linarith
  cl_iii_b := fun j hj => by
    have hj1 : j = 1 := Fin.ext (by omega)
    subst hj1; rfl
  cl_iii_c := fun i j hij => by
    simp only [siegelTowerPkg, BoundDatum.constUnit_C_ord, one_mul]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact le_rfl
    · exact siegelScale_bounds.2.2.2.2
    · exact absurd hij (by decide)
    · exact le_rfl
  cl_iii_d := fun i j z _ => by
    obtain ⟨hs0_pos, _, hs1_pos, _, _⟩ := siegelScale_bounds
    rw [dz_imag_add_coreE]
    simp only [siegelTowerPkg, BoundDatum.constUnit_C_iii, one_mul]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · simp [Real.norm_of_nonneg hs0_pos.le]
    · simp [hs1_pos.le]
    · simp [hs0_pos.le]
    · simp [Real.norm_of_nonneg hs1_pos.le]
  cl_iii_e := fun z _ => by
    obtain ⟨hs0_pos, _, hs1_pos, _, _⟩ := siegelScale_bounds
    have hdet :
        (Catlin.holJacMatrix
          (fun w : Cn 2 => Cn.mk ![(t : ℂ) * Complex.I, 0] + siegelCoreE w) z).det =
          (siegelScale0 : ℂ) * (siegelScale1 : ℂ) := by
      rw [Matrix.det_fin_two,
        Catlin.holJacMatrix_apply, Catlin.holJacMatrix_apply,
        Catlin.holJacMatrix_apply, Catlin.holJacMatrix_apply,
        dz_imag_add_coreE t 0 0 z, dz_imag_add_coreE t 1 1 z,
        dz_imag_add_coreE t 0 1 z, dz_imag_add_coreE t 1 0 z]
      simp
    rw [hdet, Fin.prod_univ_two, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs0_pos.le, Real.norm_of_nonneg hs1_pos.le]
    simp [siegelTowerPkg]
  cl_iv := W7a1.siegelSysRank1.cl_iv
  R₁ := fun _ => 0
  cl_v_smooth := contDiffOn_const
  cl_v_zero := rfl
  cl_v_dzero := by simp
  cl_v_eq := fun z _ => by simp [W7a1.siegelR, Fin.sum_univ_two]
  cl_v_a := fun _ _ _ _ => by simp
  cl_v_b := fun _ _ _ => by simp
  cl_v_c := fun _ _ _ _ _ _ => by simp
  cl_v_d := fun _ _ _ _ => by simp [siegelTowerPkg]
  Rk := fun _ _ => 0
  cl_vi_smooth := fun _ hk1 hkv => by omega
  cl_vi_eq := fun _ hk1 hkv => by omega
  cl_vi_a := fun _ hk1 hkv => by omega
  cl_vi_b := fun _ hk1 hkv => by omega
  cl_vi_c := fun _ hk1 hkv => by omega
  cl_vii := fun k i hk1 _ α β z hz => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    have hz2 : z ∈ closedPolydiscR 2 2 := fun j => (hz j).le.trans hR.2
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have heq : (W7a1.siegelLFam 1).coeff 0 = W7a1.cm1 (-1) 0 1 := by
        funext w; simp [W7a1.siegelLFam, W7a1.siegelL2, VField.coeff, W7a1.cm1]
      rw [heq]
      calc ‖wirt α β (W7a1.cm1 (-1) 0 1) z‖ ≤ 4 * ‖(-1 : ℂ)‖ :=
            norm_wirt_cm1_le_closedPolydiscR_two α β (-1) (by omega) le_rfl hz2
        _ ≤ 8 := by norm_num [siegelTowerPkg]
    · have heq : (W7a1.siegelLFam 1).coeff 1 = W7a1.cm1 1 0 0 := by
        funext w; simp [W7a1.siegelLFam, W7a1.siegelL2, VField.coeff, W7a1.cm1]
      rw [heq]
      calc ‖wirt α β (W7a1.cm1 1 0 0) z‖ ≤ 4 * ‖(1 : ℂ)‖ :=
            norm_wirt_cm1_le_closedPolydiscR_two α β 1 (by omega) (by omega) hz2
        _ ≤ 8 := by norm_num [siegelTowerPkg]
  cl_viii_levi := fun k hk1 hkp z _ => by
    have hk : k = 1 := Fin.ext (by omega)
    subst hk
    simp [W7a1.siegelLFam, CVField.ddbar_ofHol_ofBar, leviAt_def, Fin.sum_univ_two,
      W7a1.dz_dzbar_siegelR, W7a1.siegelL2, siegelTowerPkg]
  cl_viii_det := fun z _ => by
    have hdet : (leviSubmatrix W7a1.siegelLFam 1 (by decide) z).det = 1 := by
      rw [Matrix.det_fin_one]
      simp [leviSubmatrix, W7a1.siegelLFam, VField.coeff, W7a1.siegelL2]
    rw [hdet]
    simp [siegelTowerPkg]
  cl_ix_tang := fun i k hi1 hiv _ _ z _ => by
    have hi : i = 1 := Fin.ext (by omega)
    have hk0 : k = 0 := Fin.ext (by omega)
    subst hi; subst hk0
    simp [W7a1.siegelLFam, VField.apply_def, Fin.sum_univ_two, W7a1.dz_siegelR, W7a1.siegelL2]
  cl_ix_orth := fun i j hj1 hjp hi1 hiv hne =>
    False.elim (hne (Fin.ext (by omega)))
  cl_x := W7a1.siegelSysRank1.cl_x
  w := fun _ => []
  useIm := fun _ => false
  cl_xi_len := fun _ hk1 hkv => by omega
  cl_xi_alpha := fun _ hk1 hkv => by omega
  cl_xi_beta := fun _ hk1 hkv => by omega
  cl_xi_gamma := fun _ hk1 hkv => by omega
  cl_xi_delta := fun _ hk1 hkv => by omega
  cl_xii := fun _ hk1 hkv => by omega
  hR := hR
  hCx := rfl
  mapsTo_closed := fun _ _ => Set.mem_univ _
  record_ge := by
    let S := W7a1.siegelStanding
    have hγ_pos := siegelGamma_bounds.1
    have hd_le_pow : S.delta (seqPlus S.T [1, 2]) ≤ siegelGamma ^ (S.T ^ 3) :=
      (siegel_tw4 0).delta_le_pow_γ_of_lt ((siegel_tw4 0).seqPlus_lt_of_prefix ⟨[], rfl⟩)
    have hrp_le : Real.rpow (S.delta (seqPlus S.T [1, 2]))
        (((2 - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (2 + 1))⁻¹) ≤ siegelGamma := by
      have hT_pos : (0 : ℝ) < (S.T : ℝ) := Nat.cast_pos.mpr S.one_le_T
      have hexp_pos : (0 : ℝ) < ((S.T : ℝ) ^ 3)⁻¹ := inv_pos.mpr (pow_pos hT_pos 3)
      have hroot : Real.rpow (siegelGamma ^ (S.T ^ 3)) (((S.T : ℝ) ^ 3)⁻¹) = siegelGamma := by
        change (siegelGamma ^ (S.T ^ 3)) ^ (((S.T : ℝ) ^ 3)⁻¹) = siegelGamma
        rw [← Real.rpow_natCast siegelGamma (S.T ^ 3), ← Real.rpow_mul hγ_pos.le,
          Nat.cast_pow, mul_inv_cancel₀ (pow_ne_zero 3 hT_pos.ne'), Real.rpow_one]
      have h1mul : (((2 - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (2 + 1))⁻¹) = ((S.T : ℝ) ^ 3)⁻¹ := by
        norm_num
      rw [h1mul]
      exact (Real.rpow_le_rpow (S.delta_pos _).le hd_le_pow hexp_pos.le).trans_eq hroot
    change (1 / 8 : ℝ) * Real.rpow (S.delta (seqPlus S.T [1, 2]))
      (((2 - 1 : ℕ) : ℝ) * ((S.T : ℝ) ^ (2 + 1))⁻¹) ≤ siegelGamma * (1 / 8)
    linarith
  pivots_ge := fun _ hk1 hkv => by omega

private theorem siegelCoreE_norm_and_mapsTo (N g : ℕ) :
    Set.MapsTo siegelCoreE (closedPolydiscR 2 2) (polydiscR 2 (towerImgRadius N g)) ∧
    CTnorm W7a1.siegelStanding.T (closedPolydiscR 2 4) siegelCoreE ≤
      4 * Real.rpow siegelGamma (1 / (W7a1.siegelStanding.T : ℝ)) := by
  let S := W7a1.siegelStanding
  obtain ⟨hs0_pos, hs0_le, hs1_pos, hs1_le, hs0_le_s1⟩ := siegelScale_bounds
  obtain ⟨hγ_pos, _, hγ_lt⟩ := siegelGamma_bounds
  refine ⟨fun z hz j => ?_, ?_⟩
  · have hhalf : (1 / 2 : ℝ) ≤ towerImgRadius N g := half_le_towerImgRadius N g
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · have h0 : siegelCoreE z 0 = (siegelScale0 : ℂ) * z 0 := by simp [siegelCoreE]
      change ‖siegelCoreE z 0‖ < towerImgRadius N g
      rw [h0, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0_pos.le]
      nlinarith [hs0_pos, hs0_le, hz 0, norm_nonneg (z 0), hhalf]
    · have h1 : siegelCoreE z 1 = (siegelScale1 : ℂ) * z 1 := by simp [siegelCoreE]
      change ‖siegelCoreE z 1‖ < towerImgRadius N g
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs1_pos.le]
      nlinarith [hs1_pos, hs1_le, hz 1, norm_nonneg (z 1), hhalf]
  · have hdiag := ctnorm_diag_le S.T (by norm_num : (1 : ℝ) ≤ 4) hs0_pos.le hs1_pos.le
    have hmax : max siegelScale0 siegelScale1 = siegelScale1 := max_eq_right hs0_le_s1
    have hs1_le_γ : siegelScale1 ≤ Real.rpow siegelGamma (1 / (S.T : ℝ)) := by
      have hs0_le_γ : siegelScale0 ≤ siegelGamma := by
        unfold siegelScale0 siegelKappa; linarith
      calc siegelScale1 = Real.sqrt siegelScale0 := rfl
        _ ≤ Real.sqrt siegelGamma := Real.sqrt_le_sqrt hs0_le_γ
        _ = Real.rpow siegelGamma (1 / 2) := Real.sqrt_eq_rpow siegelGamma
        _ ≤ Real.rpow siegelGamma (1 / (S.T : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_ge hγ_pos hγ_lt.le
              (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast S.two_le_T))
    calc CTnorm S.T (closedPolydiscR 2 4) siegelCoreE
        ≤ 4 * max siegelScale0 siegelScale1 := hdiag
      _ = 4 * siegelScale1 := by rw [hmax]
      _ ≤ 4 * Real.rpow siegelGamma (1 / (S.T : ℝ)) :=
          mul_le_mul_of_nonneg_left hs1_le_γ (by norm_num)

private noncomputable def siegelTowerSys (t R : ℝ) (hR : R ∈ Set.Icc (1 : ℝ) 2) :
    ∀ idx : Fin (2 - (siegelStandingAtImag t).q + 1),
      Tracked R (siegelStandingAtImag t) siegelTowerPkg idx.val (idx.val + 1)
  | ⟨0, _⟩ => siegelTrackedSys1 t R hR
  | ⟨1, _⟩ => siegelTrackedSys2 t R hR

/-- Unconditional generation-`0` `Tower` on `siegelStandingAtImag 0` (`z₀ = 0, R_0 = 2, S_0 = 4,
Λ_2 = [1, 2]`). -/
noncomputable def siegelTowerGen0 :
    Tower (siegelStandingAtImag 0) 0 siegelTowerPkg 1 4 (1 / 8) [1, 2] where
  hg := Nat.zero_le _
  hCtow_nonneg := zero_le_one
  hCE_pos := by norm_num
  hκ_star := ⟨by norm_num, by norm_num⟩
  hΛ_d_mem := W7a1.siegelSysRank1.cl_i_mem
  hΛ_d_len := rfl
  rank := fun idx => idx.val
  sys := siegelTowerSys 0
    (towerRg (NGamma 2 (siegelStandingAtImag 0).q (siegelStandingAtImag 0).T) 0)
    (towerRg_mem_Icc (Nat.zero_le _))
  tw1_multitype := fun idx => by
    have hlt : idx.val < 2 := idx.isLt
    rcases (by omega : idx.val = 0 ∨ idx.val = 1) with h0 | h1
    · have hi : idx = ⟨0, by decide⟩ := Fin.ext h0
      subst hi; rfl
    · have hi : idx = ⟨1, by decide⟩ := Fin.ext h1
      subst hi; rfl
  H := fun _ => siegelCoreE
  E := fun _ => siegelCoreE
  E_inv := fun _ => siegelCoreEInv
  Θ_L := fun _ => _root_.id
  Θ_L_inv := fun _ => _root_.id
  Θ_R := fun _ => _root_.id
  Θ_R_inv := fun _ => _root_.id
  γ := fun _ => siegelGamma
  κ := fun _ => siegelKappa
  lam_prime := fun _ => ((siegelStandingAtImag 0).T : ℝ)
  tw2 := fun idx => by
    have hi : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
    subst hi
    obtain ⟨hpolyE, hpolyEInv, hLE, hRE, hE0, _⟩ := siegelCoreE_props
    obtain ⟨hmapsE, hnormE⟩ :=
      siegelCoreE_norm_and_mapsTo (NGamma 2 (siegelStandingAtImag 0).q (siegelStandingAtImag 0).T) 0
    have hid_sub : (_root_.id - _root_.id : Cn 2 → Cn 2) = 0 := sub_self _
    refine
      { ψ_comp := rfl
        H_fact := rfl
        H_zero := hE0
        H_mapsTo := hmapsE
        E_poly := hpolyE.isHolPolyMap
        E_inv_poly := hpolyEInv.isHolPolyMap
        E_leftInv := hLE
        E_rightInv := hRE
        E_zero := hE0
        E_head := fun j hj z => by
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
          subst hj0
          have hrp1 : Real.rpow (siegelGamma * siegelKappa)
              (listRecip 2 (_root_.List.take 1 [1, 2]) 0) = siegelScale0 := by
            have hrec : listRecip 2 (_root_.List.take 1 [1, 2]) 0 = 1 := by simp [listRecip]
            rw [hrec]
            exact Real.rpow_one _
          change siegelCoreE z 0 =
            (Real.rpow (siegelGamma * siegelKappa)
              (listRecip 2 (_root_.List.take 1 [1, 2]) 0) : ℂ) * z 0
          rw [hrp1]
          simp [siegelCoreE]
        E_tail := fun j _ z w hzw => by
          have hj1 : j = 1 := Fin.ext (by omega)
          subst hj1
          simp [siegelCoreE, hzw 1 le_rfl]
        E_norm := hnormE
        γ_mem := ⟨siegelGamma_bounds.1, siegelGamma_bounds.2.2⟩
        κ_mem := ⟨le_rfl, by norm_num [siegelKappa]⟩
        Θ_L_poly := IsHolPolyMap.id
        Θ_L_inv_poly := IsHolPolyMap.id
        Θ_L_leftInv := fun _ => rfl
        Θ_L_rightInv := fun _ => rfl
        Θ_R_poly := IsHolPolyMap.id
        Θ_R_inv_poly := IsHolPolyMap.id
        Θ_R_leftInv := fun _ => rfl
        Θ_R_rightInv := fun _ => rfl
        Θ_L_upper := IsUpperTriangularMap.id
        Θ_R_upper := IsUpperTriangularMap.id
        Θ_L_trans := IsTailTranslationFrom.id 1
        Θ_R_trans := IsTailTranslationFrom.id 2
        Θ_L_norm := by rw [hid_sub, CTnorm_zero]; positivity
        Θ_L_inv_norm := by rw [hid_sub, CTnorm_zero]; positivity
        Θ_R_norm := by
          rw [hid_sub, CTnorm_zero]
          exact mul_nonneg zero_le_one (pow_nonneg siegelGamma_bounds.1.le 3)
        Θ_R_inv_norm := by
          rw [hid_sub, CTnorm_zero]
          exact mul_nonneg zero_le_one (pow_nonneg siegelGamma_bounds.1.le 3) }
  tw3 := fun idx => by
    have hi : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
    subst hi
    refine
      { rSys_eq := fun i hi_or z _ => by
          have hi0 : i = 0 := by
            rcases hi_or with h | ⟨h1, h2⟩
            · exact Fin.ext h
            · exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl 1)
          subst hi0
          have hrp_inv : Real.rpow (siegelGamma * siegelKappa)
              (-(listRecip 2 (_root_.List.take 1 [1, 2]) 0)) = siegelScale0⁻¹ := by
            have hrec : listRecip 2 (_root_.List.take 1 [1, 2]) 0 = 1 := by simp [listRecip]
            rw [hrec]
            exact Real.rpow_neg_one siegelScale0
          change W7a1.siegelR z =
            Real.rpow (siegelGamma * siegelKappa)
              (-(listRecip 2 (_root_.List.take 1 [1, 2]) 0)) *
              W7a1.siegelR (siegelCoreE z)
          rw [hrp_inv, siegelCoreE_props.2.2.2.2.2 z, inv_mul_cancel_left₀ siegelScale_bounds.1.ne']
        Pi_eq := by
          change siegelScale0 = 1 * siegelGamma * siegelKappa
          unfold siegelScale0; ring }
  tw4 := fun idx => by
    have hi : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
    subst hi
    exact siegel_tw4 0

/-- Unconditional generation-`1` `Tower` on `P_{R_1}` (`R_1 < R_0`) at the shifted boundary point
`siegelShiftPt = (i τ, 0) ≠ 0`, with genuinely non-identity two-sided factors `Θ_L ≠ id` and
`Θ_R ≠ id`. -/
noncomputable def siegelTowerGen1 :
    Tower (siegelStandingAtImag siegelShiftTau) 1 siegelTowerPkg 1 4 (1 / 8) [1, 2] where
  hg := NGamma_pos 2 1 W7a1.siegelStanding.T
  hCtow_nonneg := zero_le_one
  hCE_pos := by norm_num
  hκ_star := ⟨by norm_num, by norm_num⟩
  hΛ_d_mem := W7a1.siegelSysRank1.cl_i_mem
  hΛ_d_len := rfl
  rank := fun idx => idx.val
  sys := siegelTowerSys siegelShiftTau
    (towerRg (NGamma 2 (siegelStandingAtImag siegelShiftTau).q
      (siegelStandingAtImag siegelShiftTau).T) 1)
    (towerRg_mem_Icc (NGamma_pos 2 1 W7a1.siegelStanding.T))
  tw1_multitype := fun idx => by
    have hlt : idx.val < 2 := idx.isLt
    rcases (by omega : idx.val = 0 ∨ idx.val = 1) with h0 | h1
    · have hi : idx = ⟨0, by decide⟩ := Fin.ext h0
      subst hi; rfl
    · have hi : idx = ⟨1, by decide⟩ := Fin.ext h1
      subst hi; rfl
  H := fun _ => siegelCoreE
  E := fun _ => siegelCoreE
  E_inv := fun _ => siegelCoreEInv
  Θ_L := fun _ z => z + Cn.mk ![((siegelScale0 * siegelShiftTau : ℝ) : ℂ) * Complex.I, 0]
  Θ_L_inv := fun _ w => w - Cn.mk ![((siegelScale0 * siegelShiftTau : ℝ) : ℂ) * Complex.I, 0]
  Θ_R := fun _ z => z + Cn.mk ![(siegelShiftTau : ℂ) * Complex.I, 0]
  Θ_R_inv := fun _ w => w - Cn.mk ![(siegelShiftTau : ℂ) * Complex.I, 0]
  γ := fun _ => siegelGamma
  κ := fun _ => siegelKappa
  lam_prime := fun _ => ((siegelStandingAtImag siegelShiftTau).T : ℝ)
  tw2 := fun idx => by
    have hi : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
    subst hi
    obtain ⟨hpolyE, hpolyEInv, hLE, hRE, hE0, _⟩ := siegelCoreE_props
    obtain ⟨hmapsE, hnormE⟩ :=
      siegelCoreE_norm_and_mapsTo
        (NGamma 2 (siegelStandingAtImag siegelShiftTau).q
          (siegelStandingAtImag siegelShiftTau).T) 1
    let vR : Cn 2 := Cn.mk ![(siegelShiftTau : ℂ) * Complex.I, 0]
    let vL : Cn 2 := Cn.mk ![((siegelScale0 * siegelShiftTau : ℝ) : ℂ) * Complex.I, 0]
    have hτ_pos : 0 < siegelShiftTau :=
      mul_pos (by norm_num) (pow_pos siegelGamma_bounds.1 3)
    have hτ_le : |siegelShiftTau| ≤ 1 * siegelGamma ^ 3 := by
      rw [abs_of_pos hτ_pos]
      unfold siegelShiftTau
      nlinarith [pow_pos siegelGamma_bounds.1 3]
    have hs0τ_le : |siegelScale0 * siegelShiftTau| ≤ 1 * siegelGamma ^ 2 := by
      have hs0τ_pos : 0 < siegelScale0 * siegelShiftTau :=
        mul_pos siegelScale_bounds.1 hτ_pos
      rw [abs_of_pos hs0τ_pos]
      have hs0_le : siegelScale0 ≤ 1 := by linarith [siegelScale_bounds.2.1]
      have hγ3_le : siegelGamma ^ 3 ≤ siegelGamma ^ 2 :=
        pow_le_pow_of_le_one siegelGamma_bounds.1.le siegelGamma_bounds.2.2.le (by decide)
      unfold siegelShiftTau
      nlinarith [siegelScale_bounds.1, pow_pos siegelGamma_bounds.1 3]
    have hsub_poly : ∀ v : Cn 2, IsHolPolyMap (fun w : Cn 2 => w - v) := fun v => by
      have heq : (fun w : Cn 2 => w - v) = fun w => w + (-v) := funext fun w => sub_eq_add_neg w v
      rw [heq]
      exact (IsPolyAutomorphism.add_const (-v)).isHolPolyMap
    refine
      { ψ_comp := rfl
        H_fact := by
          funext z; apply Cn.ext; intro j
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
          · simp [siegelCoreE]; ring
          · simp [siegelCoreE]
        H_zero := hE0
        H_mapsTo := hmapsE
        E_poly := hpolyE.isHolPolyMap
        E_inv_poly := hpolyEInv.isHolPolyMap
        E_leftInv := hLE
        E_rightInv := hRE
        E_zero := hE0
        E_head := fun j hj z => by
          have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
          subst hj0
          have hrp1 : Real.rpow (siegelGamma * siegelKappa)
              (listRecip 2 (_root_.List.take 1 [1, 2]) 0) = siegelScale0 := by
            have hrec : listRecip 2 (_root_.List.take 1 [1, 2]) 0 = 1 := by simp [listRecip]
            rw [hrec]
            exact Real.rpow_one _
          change siegelCoreE z 0 =
            (Real.rpow (siegelGamma * siegelKappa)
              (listRecip 2 (_root_.List.take 1 [1, 2]) 0) : ℂ) * z 0
          rw [hrp1]
          simp [siegelCoreE]
        E_tail := fun j _ z w hzw => by
          have hj1 : j = 1 := Fin.ext (by omega)
          subst hj1
          simp [siegelCoreE, hzw 1 le_rfl]
        E_norm := hnormE
        γ_mem := ⟨siegelGamma_bounds.1, siegelGamma_bounds.2.2⟩
        κ_mem := ⟨le_rfl, by norm_num [siegelKappa]⟩
        Θ_L_poly := (IsPolyAutomorphism.add_const vL).isHolPolyMap
        Θ_L_inv_poly := hsub_poly vL
        Θ_L_leftInv := fun z => add_sub_cancel_right z vL
        Θ_L_rightInv := fun w => sub_add_cancel w vL
        Θ_R_poly := (IsPolyAutomorphism.add_const vR).isHolPolyMap
        Θ_R_inv_poly := hsub_poly vR
        Θ_R_leftInv := fun z => add_sub_cancel_right z vR
        Θ_R_rightInv := fun w => sub_add_cancel w vR
        Θ_L_upper := fun m z w hzw => by simp [hzw m le_rfl]
        Θ_R_upper := fun m z w hzw => by simp [hzw m le_rfl]
        Θ_L_trans := IsTailTranslationFrom.add_const 1 vL
        Θ_R_trans := IsTailTranslationFrom.add_const 2 vR
        Θ_L_norm := by
          have hsub : ((fun z : Cn 2 => z + vL) - (_root_.id : Cn 2 → Cn 2)) = fun _ => vL := by
            funext z; exact add_sub_cancel_left z vL
          rw [hsub]
          exact (ctnorm_const_imag0_le _ _ (siegelScale0 * siegelShiftTau)).trans hs0τ_le
        Θ_L_inv_norm := by
          have hsub : ((fun z : Cn 2 => z - vL) - (_root_.id : Cn 2 → Cn 2)) =
              fun _ => Cn.mk ![((-(siegelScale0 * siegelShiftTau) : ℝ) : ℂ) * Complex.I, 0] := by
            funext z; apply Cn.ext; intro j
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [vL]
          rw [hsub]
          exact (ctnorm_const_imag0_le _ _ (-(siegelScale0 * siegelShiftTau))).trans
            ((abs_neg _).trans_le hs0τ_le)
        Θ_R_norm := by
          have hsub : ((fun z : Cn 2 => z + vR) - (_root_.id : Cn 2 → Cn 2)) = fun _ => vR := by
            funext z; exact add_sub_cancel_left z vR
          rw [hsub]
          exact (ctnorm_const_imag0_le _ _ siegelShiftTau).trans hτ_le
        Θ_R_inv_norm := by
          have hsub : ((fun z : Cn 2 => z - vR) - (_root_.id : Cn 2 → Cn 2)) =
              fun _ => Cn.mk ![((-siegelShiftTau : ℝ) : ℂ) * Complex.I, 0] := by
            funext z; apply Cn.ext; intro j
            rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [vR]
          rw [hsub]
          exact (ctnorm_const_imag0_le _ _ (-siegelShiftTau)).trans
            ((abs_neg _).trans_le hτ_le) }
  tw3 := fun idx => by
    have hi : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
    subst hi
    refine
      { rSys_eq := fun i hi_or z _ => by
          have hi0 : i = 0 := by
            rcases hi_or with h | ⟨h1, h2⟩
            · exact Fin.ext h
            · exact absurd (Nat.lt_of_le_of_lt h1 h2) (Nat.lt_irrefl 1)
          subst hi0
          have hrp_inv : Real.rpow (siegelGamma * siegelKappa)
              (-(listRecip 2 (_root_.List.take 1 [1, 2]) 0)) = siegelScale0⁻¹ := by
            have hrec : listRecip 2 (_root_.List.take 1 [1, 2]) 0 = 1 := by simp [listRecip]
            rw [hrec]
            exact Real.rpow_neg_one siegelScale0
          change W7a1.siegelR z =
            Real.rpow (siegelGamma * siegelKappa)
              (-(listRecip 2 (_root_.List.take 1 [1, 2]) 0)) *
              W7a1.siegelR (siegelCoreE z)
          rw [hrp_inv, siegelCoreE_props.2.2.2.2.2 z, inv_mul_cancel_left₀ siegelScale_bounds.1.ne']
        Pi_eq := by
          change siegelScale0 = 1 * siegelGamma * siegelKappa
          unfold siegelScale0; ring }
  tw4 := fun idx => by
    have hi : idx = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp idx.isLt)
    subst hi
    exact siegel_tw4 siegelShiftTau

/-- End-to-end verification of `siegelTowerGen0` and `siegelTowerGen1`, including radius shrinking,
non-identity two-sided transition factors `Θ_L ≠ id` and `Θ_R ≠ id`, `(TW4)` link consequences,
`lift_step_eq`, `rank_mono`, and `mono_gen`. -/
theorem siegelTowers_multi_gen_checks :
    let T0 := siegelTowerGen0
    let T1 := siegelTowerGen1
    let idx0 : Fin (2 - (siegelStandingAtImag 0).q) := ⟨0, by decide⟩
    T0.initRank = 0 ∧
    T0.topRank = 1 ∧
    T0.topSys.Λ = [1, 2] ∧
    T0.Rg = 2 ∧
    T0.Sg = 4 ∧
    T1.Rg < T0.Rg ∧
    T1.Sg < T0.Sg ∧
    T1.Θ_L ⟨0, by decide⟩ ≠ _root_.id ∧
    T1.Θ_R ⟨0, by decide⟩ ≠ _root_.id ∧
    seqPlus (siegelStandingAtImag 0).T [1, 2] < T0.Λ_next idx0 ∧
    (siegelStandingAtImag 0).delta (seqPlus (siegelStandingAtImag 0).T [1, 2]) ≤
      (T0.γ idx0) ^ ((siegelStandingAtImag 0).T ^ 3) ∧
    (∀ z' : Cn 2, (T0.sys idx0.castSucc).ψInv z' = T0.H idx0 ((T0.sys idx0.succ).ψInv z')) ∧
    T0.rank idx0.castSucc ≤ T0.rank idx0.succ ∧
    Nonempty (Tower (siegelStandingAtImag 0) 1 siegelTowerPkg 2 5 (1 / 16) [1, 2]) := by
  intro T0 T1 idx0
  have hτ_pos : 0 < siegelShiftTau :=
    mul_pos (by norm_num) (pow_pos siegelGamma_bounds.1 3)
  have hs0τ_pos : 0 < siegelScale0 * siegelShiftTau :=
    mul_pos siegelScale_bounds.1 hτ_pos
  have h1N : 1 ≤ NGamma 2 (siegelStandingAtImag 0).q (siegelStandingAtImag 0).T :=
    NGamma_pos 2 1 W7a1.siegelStanding.T
  refine ⟨T0.initRank_eq_zero, rfl, T0.topSys_Λ,
    towerRg_zero _, towerSg_zero _,
    ?_, ?_, ?_, ?_,
    T0.seqPlus_Λ_d_lt_Λ_next idx0,
    T0.delta_seqPlus_top_le_pow_γ idx0,
    T0.lift_step_eq idx0,
    T0.rank_mono idx0,
    ⟨T0.mono_gen (Nat.zero_le 1) h1N (ConstPackage.Dominates.refl _)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩⟩
  · change towerRg (NGamma 2 W7a1.siegelStanding.q W7a1.siegelStanding.T) 1 <
      towerRg (NGamma 2 W7a1.siegelStanding.q W7a1.siegelStanding.T) 0
    have hstep := towerRg_step (NGamma 2 W7a1.siegelStanding.q W7a1.siegelStanding.T) 0
    have hinv : (0 : ℝ) < 1 / ((NGamma 2 W7a1.siegelStanding.q W7a1.siegelStanding.T : ℝ) + 1) := by
      positivity
    linarith
  · change towerSg (NGamma 2 W7a1.siegelStanding.q W7a1.siegelStanding.T) 1 <
      towerSg (NGamma 2 W7a1.siegelStanding.q W7a1.siegelStanding.T) 0
    have hstep := towerSg_step (NGamma 2 W7a1.siegelStanding.q W7a1.siegelStanding.T) 0
    have hinv : (0 : ℝ) < 1 / ((NGamma 2 W7a1.siegelStanding.q W7a1.siegelStanding.T : ℝ) + 1) := by
      positivity
    linarith
  · intro heq
    have h0 := congrArg (fun F : Cn 2 → Cn 2 => F 0 0) heq
    change (0 : ℂ) + ((siegelScale0 * siegelShiftTau : ℝ) : ℂ) * Complex.I = 0 at h0
    simp only [zero_add, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false] at h0
    rcases h0 with h0 | h0
    · linarith [siegelScale_bounds.1]
    · linarith [hτ_pos]
  · intro heq
    have h0 := congrArg (fun F : Cn 2 → Cn 2 => F 0 0) heq
    change (0 : ℂ) + (siegelShiftTau : ℂ) * Complex.I = 0 at h0
    simp only [zero_add, mul_eq_zero, Complex.ofReal_eq_zero, Complex.I_ne_zero, or_false] at h0
    linarith

end SiegelTowers


/-! ## 4. Concrete `Stage3Data`, growing `Stage4Ops`, unconditional `IsInitialStage4`, and `constantOrder` -/

/-- Bounded-chart `standing 2` instance (`U₀ = Metric.ball 0 2`) on the Siegel hypersurface. -/
noncomputable def siegelBoundedStanding (hDq : Dq W7a1.siegelR 0 1 < ⊤) : standing 2 where
  q := 1
  two_le_n := le_rfl
  one_le_q := le_rfl
  q_le_n_sub_one := le_rfl
  Ω := W7a1.siegelOmega
  U₀ := Metric.ball (0 : Cn 2) 2
  r := W7a1.siegelR
  isDefiningOn :=
    { isOpen := Metric.isOpen_ball
      smooth := W7a1.contDiff_siegelR.contDiffOn
      dr_ne := fun z _ => W7a1.isDefiningOn_siegel.dr_ne z (Set.mem_univ z)
      mem_iff := fun _ _ => Iff.rfl }
  leviPscOn := W7a1.leviPscOn_siegel.mono (Set.subset_univ _)
  z₀ := 0
  z₀_mem_U₀ := Metric.mem_ball_self (by norm_num)
  z₀_mem_frontier := W7a1.siegelStanding.z₀'_mem_frontier
  Dq_lt_top := hDq

/-- Strictly scale a `ConstPackage`: multiply upper bounds by `a ≥ 1`, multiply lower bounds by
`b ∈ (0, 1]`, and preserve `C_x = 1`. -/
noncomputable def scaleConstPackage (a b : ℝ) (ha : 1 ≤ a) (hb : b ∈ Set.Ioc (0 : ℝ) 1)
    (P : ConstPackage) : ConstPackage where
  B :=
    { C := fun m => a * P.B.C m
      C_pos := fun m => mul_pos (lt_of_lt_of_le zero_lt_one ha) (P.B.C_pos m)
      C_iii := a * P.B.C_iii
      c_iii := b * P.B.c_iii
      C_ord := a * P.B.C_ord
      C_x := 1
      c_viii := b * P.B.c_viii
      C_viii := a * P.B.C_viii
      c_xi := b * P.B.c_xi
      C_xi := a * P.B.C_xi
      one_le_C_iii := by nlinarith [ha, P.B.one_le_C_iii]
      c_iii_pos := mul_pos hb.1 P.B.c_iii_pos
      c_iii_le_one := by nlinarith [hb.1, hb.2, P.B.c_iii_pos, P.B.c_iii_le_one]
      one_le_C_ord := by nlinarith [ha, P.B.one_le_C_ord]
      one_le_C_x := le_rfl
      c_viii_pos := mul_pos hb.1 P.B.c_viii_pos
      c_viii_le_one := by nlinarith [hb.1, hb.2, P.B.c_viii_pos, P.B.c_viii_le_one]
      one_le_C_viii := by nlinarith [ha, P.B.one_le_C_viii]
      c_xi_pos := mul_pos hb.1 P.B.c_xi_pos
      c_xi_le_one := by nlinarith [hb.1, hb.2, P.B.c_xi_pos, P.B.c_xi_le_one]
      one_le_C_xi := by nlinarith [ha, P.B.one_le_C_xi] }
  hCx := rfl
  c_Pi := b * P.c_Pi
  c_Pi_pos := mul_pos hb.1 P.c_Pi_pos
  c_Pi_le_one := by nlinarith [hb.1, hb.2, P.c_Pi_pos, P.c_Pi_le_one]
  c_piv := b * P.c_piv
  c_piv_pos := mul_pos hb.1 P.c_piv_pos

/-- Strictly growing `Stage4Ops` instance (`F73` triples upper bounds and scales lower bounds by
`1/8`; `Fren` doubles upper bounds and halves lower bounds), exercising non-trivial package growth
and output-package closure on `frakK`. -/
noncomputable def growingStage4Ops : Stage4Ops where
  K₁ := siegelTowerPkg
  F73 := scaleConstPackage 3 (1 / 8) (by norm_num) ⟨by norm_num, by norm_num⟩
  Fren := scaleConstPackage 2 (1 / 2) (by norm_num) ⟨by norm_num, by norm_num⟩
  κ_fn := fun _ => 1 / 8
  hκ_fn := fun _ => ⟨by norm_num, by norm_num⟩
  C_E_fn := fun _ => 4
  hCE_fn := fun _ => by norm_num
  C_ren_fn := fun _ => 2
  hC_ren_fn := fun _ => by norm_num
  η_ren_fn := fun _ => 1 / 2
  hη_ren_fn := fun _ => by norm_num
  C_lift_fn := fun _ => 3
  hC_lift_fn := fun _ => by norm_num
  C_comp := 2
  hC_comp := by norm_num

theorem growingStage4Ops_not_F73_dominates_self (Q : ConstPackage) :
    ¬ (growingStage4Ops.F73 Q).Dominates Q := by
  intro hdom
  have h1 : 1 ≤ Q.B.C_iii := Q.B.one_le_C_iii
  have hle : 3 * Q.B.C_iii ≤ Q.B.C_iii := hdom.B_dom.C_iii_le
  linarith

/-- Unconditional Stage-4 output-package closure verification for `growingStage4Ops` (`F73 ≠ id` strictly
overflows `KStarAll` at `KStarAll`, yet every `K ∈ frakK` satisfies both `K ≤ KStarAll` and
`F73 K ≤ KStarAll`). -/
theorem growingStage4Ops_checks (hDq : Dq W7a1.siegelR 0 1 < ⊤) :
    let S := siegelBoundedStanding hDq
    growingStage4Ops.Ctow S 0 = 1 ∧
    growingStage4Ops.Ctow S 1 = 6 ∧
    growingStage4Ops.K₁ ∈ growingStage4Ops.frakK S ∧
    growingStage4Ops.κ_star S ∈ Set.Ioc (0 : ℝ) 1 ∧
    1 ≤ growingStage4Ops.C_cl S ∧
    growingStage4Ops.c_0_star S ∈ Set.Ioc (0 : ℝ) 1 ∧
    (∀ K ∈ growingStage4Ops.frakK S,
      K.Dominates (growingStage4Ops.KStarAll S) ∧
        (growingStage4Ops.F73 K).Dominates (growingStage4Ops.KStarAll S)) ∧
    ¬ (growingStage4Ops.F73 (growingStage4Ops.KStarAll S)).Dominates
        (growingStage4Ops.KStarAll S) := by
  intro S
  refine ⟨rfl, ?_,
    growingStage4Ops.K₁_mem_frakK S,
    growingStage4Ops.κ_star_mem_Ioc S,
    growingStage4Ops.one_le_C_cl S,
    growingStage4Ops.c_0_star_mem_Ioc S,
    fun K hK => ⟨growingStage4Ops.frakK_dominates_KStarAll S hK,
      growingStage4Ops.F73_frakK_dominates_KStarAll S hK⟩,
    growingStage4Ops_not_F73_dominates_self _⟩
  change growingStage4Ops.C_comp *
    (growingStage4Ops.Ctow S 0 + growingStage4Ops.C_ren_g S 0) = 6
  norm_num [growingStage4Ops, Stage4Ops.Ctow, Stage4Ops.C_ren_g]

/-- Complex coordinate partial derivatives of any affine-linear function on `ℂ²`. -/
private theorem dz_affine2 (c₀ a₀ a₁ : ℂ) (j : Fin 2) (z : Cn 2) :
    dz j (fun w : Cn 2 => c₀ + (a₀ * w 0 + a₁ * w 1)) z = if j = 0 then a₀ else a₁ := by
  have h0 : HasFDerivAt (fun w : Cn 2 => a₀ * w 0)
      (a₀ • (EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ)) z :=
    ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).hasFDerivAt (x := z)).const_mul a₀
  have h1 : HasFDerivAt (fun w : Cn 2 => a₁ * w 1)
      (a₁ • (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ)) z :=
    ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).hasFDerivAt (x := z)).const_mul a₁
  have h : HasFDerivAt (fun w : Cn 2 => c₀ + (a₀ * w 0 + a₁ * w 1))
      (a₀ • (EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ) +
        a₁ • (EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ)) z :=
    (h0.add h1).const_add c₀
  rw [dz, dzDir_of_differentiableAt_complex h.differentiableAt, h.fderiv]
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp

/-- Concrete `Stage7Thresholds` instance. -/
noncomputable def sampleStage7Thresholds : Stage7Thresholds where
  δ_init := 1 / 4
  hδ_init_pos := by norm_num
  δ_tail := 1 / 4
  hδ_tail_pos := by norm_num
  δ_73 := fun _ => 1 / 8
  hδ_73_pos := fun _ => by norm_num
  δ_tr := fun _ => 1 / 16
  hδ_tr_pos := fun _ => by norm_num
  C_63 := 2
  hC_63_pos := by norm_num

/-- Concrete `Stage3Data` witness on `siegelBoundedStanding` (`U₀ = B(0, 2)`, `U₁ = B(0, 1/4)`,
`initShearPoly z₀' u = -conj(z₀' 1) * u 1` of degree `1 ≤ S.T`, `r₀ = 1 / 8`). -/
noncomputable def siegelStage3 (hDq : Dq W7a1.siegelR 0 1 < ⊤) :
    Stage3Data (siegelBoundedStanding hDq) where
  dr_ne_closure := fun z _ => W7a1.isDefiningOn_siegel.dr_ne z (Set.mem_univ z)
  r_norm := fun _ => 8
  hr_norm_nonneg := fun _ => by norm_num
  hr_norm_bound := fun _ α β _ z hz => by
    have hz2 : z ∈ closedPolydiscR 2 2 := by
      intro j
      have hcb : z ∈ Metric.closedBall (0 : Cn 2) 2 :=
        closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall hz
      have hnz : ‖z‖ ≤ 2 := by simpa using hcb
      exact (PiLp.norm_apply_le z j).trans hnz
    have hdz_f0 : ∀ k : Fin 2,
        dzDir (Cn.e k) (fun w : Cn 2 => w 0 + conj (w 0)) = fun _ => if k = 0 then 1 else 0 := by
      intro k; funext y
      have hz0 : DifferentiableAt ℝ (fun w : Cn 2 => w 0) y :=
        ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
      have hcz0 : DifferentiableAt ℝ (fun w : Cn 2 => conj (w 0)) y :=
        Complex.conjCLE.differentiableAt.comp y hz0
      change dz k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) y = _
      have hadd : dz k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) y =
          dz k (fun w : Cn 2 => w 0) y + dz k (fun w : Cn 2 => conj (w 0)) y := by
        simp only [dz, dzDir, (hz0.hasFDerivAt.add hcz0.hasFDerivAt).fderiv, add_apply]; ring
      have hconj : dz k (fun w : Cn 2 => conj (w 0)) y = 0 := by
        apply Complex.conjCLE.injective
        change conj _ = conj 0
        rw [conj_dz]
        have hcc : (fun x : Cn 2 => conj (conj (x 0))) = fun x => x 0 :=
          funext fun x => Complex.conj_conj (x 0)
        rw [hcc, Sanity.dzbar_coord, map_zero]
      rw [hadd, Sanity.dz_coord, hconj, add_zero]
      by_cases hk : k = 0 <;> simp [hk, eq_comm]
    have hdzb_f0 : ∀ k : Fin 2,
        dzbarDir (Cn.e k) (fun w : Cn 2 => w 0 + conj (w 0)) = fun _ => if k = 0 then 1 else 0 := by
      intro k; funext y
      have hz0 : DifferentiableAt ℝ (fun w : Cn 2 => w 0) y :=
        ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
      have hcz0 : DifferentiableAt ℝ (fun w : Cn 2 => conj (w 0)) y :=
        Complex.conjCLE.differentiableAt.comp y hz0
      change dzbar k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) y = _
      have hadd : dzbar k ((fun w : Cn 2 => w 0) + (fun w : Cn 2 => conj (w 0))) y =
          dzbar k (fun w : Cn 2 => w 0) y + dzbar k (fun w : Cn 2 => conj (w 0)) y := by
        simp only [dzbar, dzbarDir, (hz0.hasFDerivAt.add hcz0.hasFDerivAt).fderiv, add_apply]; ring
      have hconj : dzbar k (fun w : Cn 2 => conj (w 0)) y = if (0 : Fin 2) = k then 1 else 0 := by
        rw [← conj_dz (f := fun w : Cn 2 => w 0), Sanity.dz_coord]
        by_cases hk : (0 : Fin 2) = k <;> simp [hk]
      rw [hadd, Sanity.dzbar_coord, zero_add, hconj]
      by_cases hk : k = 0 <;> simp [hk, eq_comm]
    let f₀ : Cn 2 → ℂ := fun w => w 0 + conj (w 0)
    let g₀ : Cn 2 → ℂ := W7a1.cm1 1 1 1
    have hz0_cd : ContDiff ℝ ∞ (fun w : Cn 2 => w 0) :=
      ((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have hz1_cd : ContDiff ℝ ∞ (fun w : Cn 2 => w 1) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have hf₀_on : ContDiffOn ℝ ∞ f₀ Set.univ :=
      (hz0_cd.add (Complex.conjCLE.contDiff.comp hz0_cd)).contDiffOn
    have hg₀_on : ContDiffOn ℝ ∞ g₀ Set.univ :=
      ((contDiff_const.mul (hz1_cd.pow 1)).mul
        ((Complex.conjCLE.contDiff.comp hz1_cd).pow 1)).contDiffOn
    have heq_r : cplx W7a1.siegelR = f₀ + g₀ := funext W7a1.cplx_siegelR
    have hadd := wirt_add_on α β hf₀_on hg₀_on isOpen_univ (by simp) (Set.mem_univ z)
    change ‖wirt α β (cplx W7a1.siegelR) z‖ ≤ 8
    rw [heq_r, hadd]
    have hf0_le : ‖wirt α β f₀ z‖ ≤ 4 := by
      have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
      simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil, f₀]
      cases β 1 with
      | succ m =>
        rw [Function.iterate_succ_apply, hdzb_f0 1]
        have h0fn : (fun _ : Cn 2 => if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0 := by
          funext u; simp
        rw [h0fn, iter_dzbarDir_zero2, iter_dzbarDir_zero2, iter_dzDir_zero2, iter_dzDir_zero2]
        simp
      | zero =>
        rw [Function.iterate_zero, id_eq]
        cases β 0 with
        | zero =>
          rw [Function.iterate_zero, id_eq]
          cases α 1 with
          | succ m =>
            rw [Function.iterate_succ_apply, hdz_f0 1]
            have h0fn : (fun _ : Cn 2 => if (1 : Fin 2) = 0 then (1 : ℂ) else 0) = 0 := by
              funext u; simp
            rw [h0fn, iter_dzDir_zero2, iter_dzDir_zero2]
            simp
          | zero =>
            rw [Function.iterate_zero, id_eq]
            cases α 0 with
            | zero =>
              rw [Function.iterate_zero, id_eq]
              calc ‖z 0 + conj (z 0)‖ ≤ ‖z 0‖ + ‖conj (z 0)‖ := norm_add_le _ _
                _ = ‖z 0‖ + ‖z 0‖ := by rw [RCLike.norm_conj]
                _ ≤ 2 + 2 := add_le_add (hz2 0) (hz2 0)
                _ = 4 := by norm_num
            | succ m =>
              rw [Function.iterate_succ_apply, hdz_f0 0]
              simp only [↓reduceIte, iter_dzDir_const2]
              by_cases hm : m = 0 <;> simp [hm]
        | succ m =>
          rw [Function.iterate_succ_apply, hdzb_f0 0]
          simp only [↓reduceIte]
          cases m with
          | zero =>
            rw [Function.iterate_zero, id_eq]
            cases α 1 with
            | succ k =>
              rw [Function.iterate_succ_apply]
              have hd0 : dzDir (Cn.e (1 : Fin 2)) (fun _ : Cn 2 => (1 : ℂ)) = 0 := by
                funext u; simp [dzDir]
              rw [hd0, iter_dzDir_zero2, iter_dzDir_zero2]; simp
            | zero =>
              rw [Function.iterate_zero, id_eq, iter_dzDir_const2]
              by_cases ha0 : α 0 = 0 <;> simp [ha0]
          | succ k =>
            rw [Function.iterate_succ_apply]
            have hd0 : dzbarDir (Cn.e (0 : Fin 2)) (fun _ : Cn 2 => (1 : ℂ)) = 0 := by
              funext u; simp [dzbarDir]
            rw [hd0, iter_dzbarDir_zero2, iter_dzDir_zero2, iter_dzDir_zero2]; simp
    have hg0_le : ‖wirt α β g₀ z‖ ≤ 4 := by
      simpa [g₀] using norm_wirt_cm1_le_closedPolydiscR_two α β 1 le_rfl le_rfl hz2
    calc ‖wirt α β f₀ z + wirt α β g₀ z‖
        ≤ ‖wirt α β f₀ z‖ + ‖wirt α β g₀ z‖ := norm_add_le _ _
      _ ≤ 4 + 4 := add_le_add hf0_le hg0_le
      _ = 8 := by norm_num
  rad_U₁ := 1 / 4
  hrad_U₁_pos := by norm_num
  closedBall_U₁_sub := Metric.closedBall_subset_ball (by norm_num)
  c_dz1 := 1
  hc_dz1_pos := zero_lt_one
  h_dz1_ge := fun z _ => by simp [siegelBoundedStanding, W7a1.dz_siegelR]
  initShearPoly := fun z₀' u => -conj (z₀' 1) * u 1
  h_initShear_poly := fun z₀' _ =>
    (isHolPolyFn_const (-conj (z₀' 1))).mul_fn (isHolPolyFn_coord 1)
  h_initShear_zero := fun _ _ => by simp
  h_initShear_tail := fun _ _ u w huw => by simp [huw 1 le_rfl]
  h_initShear_deg := fun z₀' _ ν hν => by
    have h2 : 2 ≤ ν 0 + ν 1 := by
      have h1T := (siegelBoundedStanding hDq).one_le_T
      have habs : midxAbs ν = ν 0 + ν 1 := Fin.sum_univ_two ν
      omega
    have hdz_sh : ∀ k : Fin 2,
        dzDir (Cn.e k) (fun u : Cn 2 => -conj (z₀' 1) * u 1) =
          fun _ => if k = 0 then (0 : ℂ) else -conj (z₀' 1) := by
      intro k; funext u
      have heq_fn : (fun w : Cn 2 => -conj (z₀' 1) * w 1) =
          fun w => (0 : ℂ) + ((0 : ℂ) * w 0 + (-conj (z₀' 1)) * w 1) := by
        funext w; ring
      rw [heq_fn]
      exact dz_affine2 0 0 (-conj (z₀' 1)) k u
    have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
    simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil,
      Pi.zero_apply, Function.iterate_zero, id_eq]
    cases hν1 : ν 1 with
    | zero =>
      obtain ⟨m, hm⟩ : ∃ m, ν 0 = m + 1 := ⟨ν 0 - 1, by omega⟩
      rw [Function.iterate_zero, id_eq, hm, Function.iterate_succ_apply, hdz_sh 0]
      have h0fn : (fun _ : Cn 2 => if (0 : Fin 2) = 0 then (0 : ℂ) else -conj (z₀' 1)) = 0 := by
        funext u; simp
      rw [h0fn, iter_dzDir_zero2]
    | succ m =>
      rw [Function.iterate_succ_apply, hdz_sh 1]
      simp only [one_ne_zero, ↓reduceIte, iter_dzDir_const2]
      cases m with
      | zero =>
        simp only [↓reduceIte, iter_dzDir_const2]
        have hν0_ne : ν 0 ≠ 0 := by omega
        simp [hν0_ne]
      | succ k =>
        simp [iter_dzDir_zero2]
  h_initShear_pj := fun z₀' hz => by
    let S := siegelBoundedStanding hDq
    have hr0 : W7a1.siegelR z₀' = 0 :=
      (S.isDefiningOn.mem_frontier_iff (Metric.closedBall_subset_ball (by norm_num) hz.1)).mp
        hz.2
    have heq_fn :
        (fun u : Cn 2 => W7a1.siegelR (z₀' + coordShear ⟨0, S.n_pos⟩
          (dz ⟨0, S.n_pos⟩ (cplx W7a1.siegelR) z₀')⁻¹
          (fun v => -conj (z₀' 1) * v 1) u)) = W7a1.siegelR := by
      funext u
      have hdz0 : dz ⟨0, S.n_pos⟩ (cplx W7a1.siegelR) z₀' = 1 := by
        simp [W7a1.dz_siegelR]
      rw [hdz0, inv_one]
      have hnorm_add : ‖z₀' 1 + u 1‖ ^ 2 =
          ‖z₀' 1‖ ^ 2 + 2 * (conj (z₀' 1) * u 1).re + ‖u 1‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          ← Complex.normSq_eq_norm_sq]
        simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
        ring
      have h0_coord : (z₀' + coordShear (0 : Fin 2) 1 (fun v => -conj (z₀' 1) * v 1) u) 0 =
          z₀' 0 + (u 0 - conj (z₀' 1) * u 1) := by
        simp [coordShear]; ring
      have h1_coord : (z₀' + coordShear (0 : Fin 2) 1 (fun v => -conj (z₀' 1) * v 1) u) 1 =
          z₀' 1 + u 1 := by
        simp [coordShear]
      change 2 * ((z₀' + coordShear (0 : Fin 2) 1 (fun v => -conj (z₀' 1) * v 1) u) 0).re +
        ‖(z₀' + coordShear (0 : Fin 2) 1 (fun v => -conj (z₀' 1) * v 1) u) 1‖ ^ 2 =
        2 * (u 0).re + ‖u 1‖ ^ 2
      rw [h0_coord, h1_coord, hnorm_add]
      simp only [Complex.add_re, Complex.sub_re]
      linarith [show 2 * (z₀' 0).re + ‖z₀' 1‖ ^ 2 = 0 from hr0]
    change SatisfiesPJ S.T ⟨0, S.n_pos⟩
      (fun u : Cn 2 => W7a1.siegelR (z₀' + coordShear ⟨0, S.n_pos⟩
        (dz ⟨0, S.n_pos⟩ (cplx W7a1.siegelR) z₀')⁻¹
        (fun v => -conj (z₀' 1) * v 1) u))
    rw [heq_fn]
    exact ((W7bb.siegelR_jet_normal_forms S.T).1.2 S.n_pos).2
  r₀ := 1 / 8
  hr₀_mem := ⟨by norm_num, by norm_num⟩
  h_initChart_mapsTo := fun z₀' hz ζ hζ => by
    let S := siegelBoundedStanding hDq
    have hnz₀ : ‖z₀'‖ ≤ 1 / 4 := by
      simpa [siegelBoundedStanding] using hz.1
    have hnz₀1 : ‖z₀' 1‖ ≤ 1 / 4 := (PiLp.norm_apply_le z₀' 1).trans hnz₀
    have hdz0 : dz ⟨0, S.n_pos⟩ (cplx S.r) z₀' = 1 := by
      simp [S, siegelBoundedStanding, W7a1.dz_siegelR]
    let w : Cn 2 := coordShear ⟨0, S.n_pos⟩ (dz ⟨0, S.n_pos⟩ (cplx S.r) z₀')⁻¹
      (fun v => -conj (z₀' 1) * v 1) (((1 / 8 : ℝ) : ℂ) • ζ)
    have hw0 : ‖w 0‖ ≤ 5 / 16 := by
      have h0 : w 0 = (1 / 8 : ℂ) * ζ 0 + (-conj (z₀' 1) * ((1 / 8 : ℂ) * ζ 1)) := by
        dsimp only [w]
        rw [hdz0, inv_one]
        simp [coordShear]
      rw [h0]
      have h1 : ‖(1 / 8 : ℂ) * ζ 0‖ ≤ 1 / 4 := by
        rw [norm_mul, norm_div, norm_one, Complex.norm_ofNat]
        linarith [hζ 0]
      have h2 : ‖-conj (z₀' 1) * ((1 / 8 : ℂ) * ζ 1)‖ ≤ 1 / 16 := by
        rw [norm_mul, norm_neg, RCLike.norm_conj, norm_mul, norm_div, norm_one,
          Complex.norm_ofNat]
        have hb1 : (1 / 8 : ℝ) * ‖ζ 1‖ ≤ 1 / 4 := by linarith [hζ 1]
        calc ‖z₀' 1‖ * ((1 / 8 : ℝ) * ‖ζ 1‖)
            ≤ (1 / 4) * (1 / 4) := mul_le_mul hnz₀1 hb1 (by positivity) (by norm_num)
          _ = 1 / 16 := by norm_num
      calc ‖(1 / 8 : ℂ) * ζ 0 + -conj (z₀' 1) * ((1 / 8 : ℂ) * ζ 1)‖
          ≤ ‖(1 / 8 : ℂ) * ζ 0‖ + ‖-conj (z₀' 1) * ((1 / 8 : ℂ) * ζ 1)‖ := norm_add_le _ _
        _ ≤ 1 / 4 + 1 / 16 := add_le_add h1 h2
        _ = 5 / 16 := by norm_num
    have hw1 : ‖w 1‖ ≤ 1 / 4 := by
      have h1 : w 1 = (1 / 8 : ℂ) * ζ 1 := by
        dsimp only [w]
        simp [coordShear]
      rw [h1, norm_mul, norm_div, norm_one, Complex.norm_ofNat]
      linarith [hζ 1]
    have hnw : ‖w‖ ≤ 9 / 16 := by
      have hw_decomp : w = w 0 • Cn.e 0 + w 1 • Cn.e 1 := by
        apply Cn.ext; intro j
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp
      rw [hw_decomp]
      calc ‖w 0 • Cn.e (0 : Fin 2) + w 1 • Cn.e (1 : Fin 2)‖
          ≤ ‖w 0 • Cn.e (0 : Fin 2)‖ + ‖w 1 • Cn.e (1 : Fin 2)‖ := norm_add_le _ _
        _ = ‖w 0‖ + ‖w 1‖ := by simp [norm_smul]
        _ ≤ 5 / 16 + 1 / 4 := add_le_add hw0 hw1
        _ = 9 / 16 := by norm_num
    change z₀' + w ∈ Metric.ball (0 : Cn 2) 2
    rw [Metric.mem_ball, dist_zero_right]
    calc ‖z₀' + w‖ ≤ ‖z₀'‖ + ‖w‖ := norm_add_le _ _
      _ ≤ 1 / 4 + 9 / 16 := add_le_add hnz₀ hnw
      _ < 2 := by norm_num

private theorem dz_ψ₁_siegel (hDq : Dq W7a1.siegelR 0 1 < ⊤) (z₀' : Cn 2)
    (i j : Fin 2) (z : Cn 2) :
    dz j (fun w => (siegelStage3 hDq).ψ₁ z₀' w i) z =
      if i = 0 then
        (if j = 0 then (1 / 8 : ℂ) else -conj (z₀' 1) * (1 / 8 : ℂ))
      else
        (if j = 0 then (0 : ℂ) else (1 / 8 : ℂ)) := by
  have hdz0 : dz (0 : Fin 2) (cplx W7a1.siegelR) z₀' = 1 := by
    simp [W7a1.dz_siegelR]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have hfn : (fun w : Cn 2 => (siegelStage3 hDq).ψ₁ z₀' w 0) =
        fun w => z₀' 0 + ((1 / 8 : ℂ) * w 0 + (-conj (z₀' 1) * (1 / 8 : ℂ)) * w 1) := by
      funext w
      change (z₀' + coordShear (0 : Fin 2) (dz (0 : Fin 2) (cplx W7a1.siegelR) z₀')⁻¹
        (fun v => -conj (z₀' 1) * v 1) (((1 / 8 : ℝ) : ℂ) • w)) 0 = _
      rw [hdz0, inv_one]
      simp [coordShear]
      ring
    rw [hfn, dz_affine2]
    simp
  · have hfn : (fun w : Cn 2 => (siegelStage3 hDq).ψ₁ z₀' w 1) =
        fun w => z₀' 1 + ((0 : ℂ) * w 0 + (1 / 8 : ℂ) * w 1) := by
      funext w
      change (z₀' + coordShear (0 : Fin 2) (dz (0 : Fin 2) (cplx W7a1.siegelR) z₀')⁻¹
        (fun v => -conj (z₀' 1) * v 1) (((1 / 8 : ℝ) : ℂ) • w)) 1 = _
      simp [coordShear]
    rw [hfn, dz_affine2]
    simp

/-- Unconditional verification of `IsInitialStage4At` at threshold `δ_init_thr = 1` for
`siegelStage3 hDq` and `siegelTowerPkg` (`c87:aux:W7b-initial` Steps 1–5). -/
theorem siegelStage3_isInitialStage4At (hDq : Dq W7a1.siegelR 0 1 < ⊤) :
    IsInitialStage4At (siegelBoundedStanding hDq) (siegelStage3 hDq) siegelTowerPkg 1 := by
  let S := siegelBoundedStanding hDq
  let st3 := siegelStage3 hDq
  intro z₀' hz₀' δ₀ hδ₀_pos hδ₀_lt _hδ_thr hδ_r0
  let S_pt := S.toStandingData hδ₀_pos hδ₀_lt z₀' (st3.closedBall_U₁_sub hz₀'.1) hz₀'.2
  let r₁_init : Cn 2 → ℝ := fun ζ => 2 * (ζ 0).re + (1 / 8) * ‖ζ 1‖ ^ 2
  let R₁_init : Cn 2 → ℝ := fun ζ => (1 / 8) * ‖ζ 1‖ ^ 2
  have hnz₀ : ‖z₀'‖ ≤ 1 / 4 := by simpa [S, st3, siegelBoundedStanding, siegelStage3] using hz₀'.1
  have hnz₀1 : ‖z₀' 1‖ ≤ 1 / 4 := (PiLp.norm_apply_le z₀' 1).trans hnz₀
  have hr0_z : W7a1.siegelR z₀' = 0 :=
    (S.isDefiningOn.mem_frontier_iff (st3.closedBall_U₁_sub hz₀'.1)).mp hz₀'.2
  have hR₁_cd : ContDiff ℝ ∞ R₁_init := by
    have hz1 : ContDiff ℝ ∞ (fun z : Cn 2 => z 1) :=
      ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff
    have heq : R₁_init = fun z => (1 / 8 : ℝ) * (z 1 * conj (z 1)).re := by
      funext z
      dsimp [R₁_init]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [heq]
    exact contDiff_const.mul
      (Complex.reCLM.contDiff.comp (hz1.mul (Complex.conjCLE.contDiff.comp hz1)))
  have hr₁_cd : ContDiff ℝ ∞ r₁_init := by
    have hz0 : ContDiff ℝ ∞ (fun z : Cn 2 => (z 0).re) :=
      Complex.reCLM.contDiff.comp
        (((EuclideanSpace.proj (0 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
    exact (contDiff_const.mul hz0).add hR₁_cd
  have hcplx_R1 : cplx R₁_init = W7a1.cm1 (1 / 8) 1 1 := by
    funext w
    dsimp [R₁_init, cplx, W7a1.cm1]
    rw [pow_one, pow_one, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  let pre : PreTrackedNoIvX 2 S_pt siegelTowerPkg 0 1 :=
    { rSys := fun _ => r₁_init
      L := fun _ => 0
      hR := ⟨by norm_num, le_rfl⟩
      hpv := le_rfl
      hvn := by decide
      smooth_r1 := hr₁_cd.contDiffOn
      smooth_rk := fun _ hk1 hkv => by omega
      smooth_Lk := fun _ hk1 hkv => by omega
      Λ := [1]
      cl_i_len := rfl
      cl_i_mem := singleton_one_mem_GammaPrime _ _ _
      cl_i_two := fun _ _ h1 hp => by omega
      ψ := st3.ψ₁ z₀'
      ψInv := st3.ψ₁Inv z₀'
      κ := st3.r₀
      cl_ii_hol_ψ := (st3.isPolyAutomorphism_ψ₁ hz₀').differentiable
      cl_ii_hol_ψInv := (st3.isHolPolyMap_ψ₁Inv hz₀').differentiable
      cl_ii_leftInv := st3.leftInverse_ψ₁Inv hz₀'
      cl_ii_rightInv := st3.rightInverse_ψ₁Inv hz₀'
      cl_ii_origin := st3.ψ₁_zero hz₀'
      cl_ii_mapsTo := (st3.ψ₁_mapsTo hz₀').mono_left (polydiscR_subset_closedPolydiscR 2)
      cl_ii_κ_pos := st3.r₀_pos
      cl_ii_r1 := fun ζ _ => by
        have hdz0 : dz (0 : Fin 2) (cplx W7a1.siegelR) z₀' = 1 := by simp [W7a1.dz_siegelR]
        let u : Cn 2 := (((1 / 8 : ℝ) : ℂ) • ζ)
        have hnorm_add : ‖z₀' 1 + u 1‖ ^ 2 =
            ‖z₀' 1‖ ^ 2 + 2 * (conj (z₀' 1) * u 1).re + ‖u 1‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq]
          simp [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
        have h0_c : (st3.ψ₁ z₀' ζ) 0 = z₀' 0 + (u 0 - conj (z₀' 1) * u 1) := by
          change (z₀' + coordShear (0 : Fin 2) (dz (0 : Fin 2) (cplx W7a1.siegelR) z₀')⁻¹
            (fun v => -conj (z₀' 1) * v 1) u) 0 = _
          rw [hdz0, inv_one]
          simp [coordShear]; ring
        have h1_c : (st3.ψ₁ z₀' ζ) 1 = z₀' 1 + u 1 := by
          change (z₀' + coordShear (0 : Fin 2) (dz (0 : Fin 2) (cplx W7a1.siegelR) z₀')⁻¹
            (fun v => -conj (z₀' 1) * v 1) u) 1 = _
          simp [coordShear]
        have hr_ψ : W7a1.siegelR (st3.ψ₁ z₀' ζ) = W7a1.siegelR u := by
          change 2 * ((st3.ψ₁ z₀' ζ) 0).re + ‖(st3.ψ₁ z₀' ζ) 1‖ ^ 2 =
            2 * (u 0).re + ‖u 1‖ ^ 2
          rw [h0_c, h1_c, hnorm_add]
          simp only [Complex.add_re, Complex.sub_re]
          linarith [show 2 * (z₀' 0).re + ‖z₀' 1‖ ^ 2 = 0 from hr0_z]
        have hu_eval : W7a1.siegelR u = (1 / 8) * r₁_init ζ := by
          have hu0 : (u 0).re = (1 / 8) * (ζ 0).re := by simp [u]
          have hu1 : ‖u 1‖ = (1 / 8) * ‖ζ 1‖ := by simp [u]
          change 2 * (u 0).re + ‖u 1‖ ^ 2 = (1 / 8) * (2 * (ζ 0).re + (1 / 8) * ‖ζ 1‖ ^ 2)
          rw [hu0, hu1]
          ring
        change r₁_init ζ = (1 / 8 : ℝ)⁻¹ * W7a1.siegelR (st3.ψ₁ z₀' ζ)
        rw [hr_ψ, hu_eval]
        ring
      M := fun _ => st3.r₀
      cl_iii_a := by
        have hd_le : S_pt.delta (seqPlus S_pt.T [1]) ≤ δ₀ :=
          deltaScale_le_self S_pt.one_le_T hδ₀_pos.le hδ₀_lt.le _
        have hd_r0 : S_pt.delta (seqPlus S_pt.T [1]) ≤ st3.r₀ ^ 4 := hd_le.trans hδ_r0
        have hpow4 : Real.rpow (st3.r₀ ^ 4) ((1 : ℝ) / 4) = st3.r₀ := by
          change (st3.r₀ ^ 4) ^ ((1 : ℝ) / 4) = st3.r₀
          rw [← Real.rpow_natCast st3.r₀ 4, ← Real.rpow_mul st3.r₀_pos.le]
          have h4 : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by norm_num
          rw [h4, Real.rpow_one]
        exact ⟨(Real.rpow_le_rpow (S_pt.delta_pos _).le hd_r0 (by norm_num)).trans_eq hpow4,
          fun _ => st3.r₀_le_one⟩
      cl_iii_b := fun _ _ => rfl
      cl_iii_c := fun _ _ _ => by simp [siegelTowerPkg]
      cl_iii_d := fun i j z _ => by
        rw [dz_ψ₁_siegel hDq z₀' i j z]
        simp only [siegelTowerPkg, BoundDatum.constUnit_C_iii, one_mul]
        change _ ≤ (1 / 8 : ℝ)
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
        · norm_num
        · simp only [↓reduceIte, one_ne_zero, norm_mul, norm_neg, RCLike.norm_conj, norm_div,
            norm_one, Complex.norm_ofNat]
          linarith [hnz₀1]
        · norm_num
        · norm_num
      cl_iii_e := fun z _ => by
        have hdet : (Catlin.holJacMatrix (st3.ψ₁ z₀') z).det = (1 / 64 : ℂ) := by
          rw [Matrix.det_fin_two,
            Catlin.holJacMatrix_apply, Catlin.holJacMatrix_apply,
            Catlin.holJacMatrix_apply, Catlin.holJacMatrix_apply,
            dz_ψ₁_siegel hDq z₀' 0 0 z, dz_ψ₁_siegel hDq z₀' 1 1 z,
            dz_ψ₁_siegel hDq z₀' 0 1 z, dz_ψ₁_siegel hDq z₀' 1 0 z]
          norm_num
        rw [hdet, Fin.prod_univ_two]
        norm_num [st3, siegelStage3, siegelTowerPkg]
      R₁ := R₁_init
      cl_v_smooth := hR₁_cd.contDiffOn
      cl_v_zero := by simp [R₁_init]
      cl_v_dzero := by
        have hz1 : DifferentiableAt ℝ (fun z : Cn 2 => z 1) 0 :=
          ((EuclideanSpace.proj (1 : Fin 2) : Cn 2 →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
        have hsq_diff : DifferentiableAt ℝ (fun z : Cn 2 => ‖z 1‖ ^ 2) 0 := by
          have heq : (fun z : Cn 2 => ‖z 1‖ ^ 2) = fun z => (z 1 * conj (z 1)).re := by
            funext z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
          rw [heq]
          exact Complex.reCLM.differentiableAt.comp 0
            (hz1.mul (Complex.conjCLE.differentiableAt.comp 0 hz1))
        have hd_sq : fderiv ℝ (fun z : Cn 2 => ‖z 1‖ ^ 2) 0 = 0 :=
          W7a1.siegelSysRank0.cl_v_dzero
        change fderiv ℝ (fun z : Cn 2 => (1 / 8 : ℝ) * ‖z 1‖ ^ 2) 0 = 0
        rw [(hsq_diff.hasFDerivAt.const_mul (1 / 8 : ℝ)).fderiv, hd_sq, smul_zero]
      cl_v_eq := fun z _ => by simp [r₁_init, R₁_init]
      cl_v_a := fun α hα0 hα1 _ => by
        have hα0' : α 0 = 0 := hα0
        obtain ⟨m, hm⟩ : ∃ m, α 1 = m + 1 := by
          have habs : midxAbs α = α 0 + α 1 := Fin.sum_univ_two α
          exact ⟨α 1 - 1, by omega⟩
        have hfin2 : _root_.List.finRange 2 = [(0 : Fin 2), (1 : Fin 2)] := by decide
        rw [hcplx_R1]
        simp only [wirt, wirtDir, hfin2, _root_.List.foldr_cons, _root_.List.foldr_nil,
          Pi.zero_apply, Function.iterate_zero, id_eq, hα0', hm]
        rw [Function.iterate_succ_apply]
        have hd1 : dzDir (Cn.e (1 : Fin 2)) (W7a1.cm1 (1 / 8) 1 1) =
            dz 1 (W7a1.cm1 (1 / 8) 1 1) := rfl
        rw [hd1, W7a1.dz_cm1_one]
        simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, Nat.cast_one, mul_one]
        cases m with
        | zero => simp [W7a1.cm1]
        | succ k =>
          rw [Function.iterate_succ_apply]
          have hd2 : dzDir (Cn.e (1 : Fin 2)) (W7a1.cm1 (1 / 8) 0 1) =
              dz 1 (W7a1.cm1 (1 / 8) 0 1) := rfl
          rw [hd2, W7a1.dz_cm1_one]
          simp [W7a1.cm1_zero_coeff, iter_dzDir_zero2]
      cl_v_b := fun _ hj1 hjp => by omega
      cl_v_c := fun _ _ hj1 hjp => by omega
      cl_v_d := fun α β z hz => by
        have hz2 : z ∈ closedPolydiscR 2 2 := fun j => (hz j).le
        rw [hcplx_R1]
        calc ‖wirt α β (W7a1.cm1 (1 / 8) 1 1) z‖ ≤ 4 * ‖(1 / 8 : ℂ)‖ :=
              norm_wirt_cm1_le_closedPolydiscR_two α β (1 / 8) le_rfl le_rfl hz2
          _ ≤ 8 := by norm_num [siegelTowerPkg]
      Rk := fun _ _ => 0
      cl_vi_smooth := fun _ hk1 hkv => by omega
      cl_vi_eq := fun _ hk1 hkv => by omega
      cl_vi_a := fun _ hk1 hkv => by omega
      cl_vi_b := fun _ hk1 hkv => by omega
      cl_vi_c := fun _ hk1 hkv => by omega
      cl_vii := fun _ _ hk1 hkv => by omega
      cl_viii_levi := fun _ hk1 hkp => by omega
      cl_viii_det := fun _ _ => by simp [siegelTowerPkg]
      cl_ix_tang := fun _ _ hi1 hiv => by omega
      cl_ix_orth := fun _ _ hj1 hjp => by omega
      w := fun _ => []
      useIm := fun _ => false
      cl_xi_len := fun _ hk1 hkv => by omega
      cl_xi_alpha := fun _ hk1 hkv => by omega
      cl_xi_beta := fun _ hk1 hkv => by omega
      cl_xi_gamma := fun _ hk1 hkv => by omega
      cl_xi_delta := fun _ hk1 hkv => by omega
      cl_xii := fun _ hk1 hkv => by omega
      mapsTo_closed := st3.ψ₁_mapsTo hz₀'
      record_ge := by
        change (1 / 8 : ℝ) * Real.rpow _ (((1 - 1 : ℕ) : ℝ) * _) ≤ 1 / 8
        simp
      pivots_ge := fun _ hk1 hkv => by omega }
  refine ⟨pre, ?_, rfl, rfl, rfl, rfl, rfl⟩
  intro α β hw
  change ‖wirt α β (cplx r₁_init) 0‖ ≤
    siegelTowerPkg.B.C_x * Real.rpow (S_pt.delta [1]) ((1 - listWt [1] (α + β)) / 2)
  have hw_sum : listWt [1] (α + β) = ((α 0 + β 0 + (α 1 + β 1) : ℕ) : ℝ) := by
    simp [listWt, Fin.sum_univ_two, listRecip]
  change listWt [1] (α + β) < 1 at hw
  rw [hw_sum] at hw
  have hsum0 : α 0 + β 0 + (α 1 + β 1) = 0 := by
    have hlt1 : α 0 + β 0 + (α 1 + β 1) < 1 := by exact_mod_cast hw
    omega
  have hα0 : α = 0 := funext fun j => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
  have hβ0 : β = 0 := funext fun j => by
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp <;> omega
  subst hα0; subst hβ0
  simp only [wirt_zero, cplx, r₁_init, PiLp.zero_apply, Complex.zero_re, mul_zero,
    norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    Complex.ofReal_zero]
  exact mul_nonneg (by simp [siegelTowerPkg]) (Real.rpow_nonneg (S_pt.delta_pos _).le _)

/-- Unconditional Stage-4 initial-package soundness `IsInitialStage4` for `siegelStage3 hDq` and
`siegelTowerPkg`. -/
theorem siegelStage3_isInitialStage4 (hDq : Dq W7a1.siegelR 0 1 < ⊤) :
    IsInitialStage4 (siegelBoundedStanding hDq) (siegelStage3 hDq) siegelTowerPkg :=
  ⟨1, zero_lt_one, siegelStage3_isInitialStage4At hDq⟩

/-- Stage-6 prefix `ConstantOrderUpToStage6` constructed via `ofInterfaceW7a`, discharging
`init_sound` unconditionally via `siegelStage3_isInitialStage4`. -/
noncomputable def siegelStage6 (hDq : Dq W7a1.siegelR 0 1 < ⊤) (hI : interfaceW7a)
    (hcomp : IsNearIdCompConst 2 (siegelBoundedStanding hDq).T growingStage4Ops.C_comp)
    (hlift : IsLiftConst (siegelBoundedStanding hDq) growingStage4Ops.C_lift_fn)
    (hren : IsRenormalizeOps (siegelBoundedStanding hDq)
      growingStage4Ops.Fren growingStage4Ops.C_ren_fn growingStage4Ops.η_ren_fn)
    (hext4 : IsThm73Ops (siegelBoundedStanding hDq)
      growingStage4Ops.F73 growingStage4Ops.κ_fn growingStage4Ops.C_E_fn) :
    ConstantOrderUpToStage6 (siegelBoundedStanding hDq) :=
  ConstantOrderUpToStage6.ofInterfaceW7a (siegelStage3 hDq) growingStage4Ops
    { comp_sound := hcomp
      lift_sound := hlift
      ren_sound := hren
      init_sound := siegelStage3_isInitialStage4 hDq
      ext_sound := hext4 }
    hI

/-- Full `constantOrder` instance constructed via `ofInterfaceW7a` and `toConstantOrder`,
discharging `init_sound` and `init_thr_sound` unconditionally on `siegelStage3 hDq`. -/
noncomputable def siegelConstantOrder (hDq : Dq W7a1.siegelR 0 1 < ⊤) (hI : interfaceW7a)
    (hcomp : IsNearIdCompConst 2 (siegelBoundedStanding hDq).T growingStage4Ops.C_comp)
    (hlift : IsLiftConst (siegelBoundedStanding hDq) growingStage4Ops.C_lift_fn)
    (hren : IsRenormalizeOps (siegelBoundedStanding hDq)
      growingStage4Ops.Fren growingStage4Ops.C_ren_fn growingStage4Ops.η_ren_fn)
    (hext4 : IsThm73Ops (siegelBoundedStanding hDq)
      growingStage4Ops.F73 growingStage4Ops.κ_fn growingStage4Ops.C_E_fn)
    (hext7 : ∀ K ∈ (siegelStage6 hDq hI hcomp hlift hren hext4).frakK,
      IsThm73OpsAt (siegelBoundedStanding hDq)
        growingStage4Ops.F73 growingStage4Ops.κ_fn growingStage4Ops.C_E_fn
        K (sampleStage7Thresholds.δ_73 K))
    (htail : (siegelStage6 hDq hI hcomp hlift hren hext4).IsTailDiscAt
      sampleStage7Thresholds.δ_tail)
    (htr :
      let S := siegelBoundedStanding hDq
      let st6 := siegelStage6 hDq hI hcomp hlift hren hext4
      ∀ {g : ℕ}, g < S.NGammaVal →
      ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
        δ₀ ≤ sampleStage7Thresholds.δ_tr g →
        δ₀ ≤ deltaSix 2 S.q S.T (st6.KStar g).B →
        δ₀ ≤ deltaSix 2 S.q S.T (st6.KStar (g + 1)).B →
        st6.Ctow (g + 1) * δ₀ ^ 2 ≤ 1 / (4 * ((S.NGammaVal : ℝ) + 1)) →
        st6.C_E_star * Real.rpow δ₀ (1 / (S.T : ℝ)) ≤ 1 / (16 * (2 : ℝ) ^ 3) →
        ∀ {z₀' : Cn 2} (hz₀V : z₀' ∈ st6.V) (hz₀f : z₀' ∈ frontier S.Ω)
          {Λ_d : _root_.List ℝ}
          (T₀ : Tower (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f) g
            (st6.KStar g) (st6.Ctow g) st6.C_E_star st6.κ_star Λ_d)
          {z' : Cn 2} (hz'V : z' ∈ st6.V) (hz'f : z' ∈ frontier S.Ω),
          ‖z' - z₀'‖ <
            Real.rpow ((st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f).delta
              (seqPlus S.T Λ_d)) (1 / 2) →
          ∀ (idx : Fin (2 - S.q))
            {η : ℝ}
            (ren_v : RenStepCoreOut
              (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
              (towerRg S.NGammaVal (g + 1)) (st6.ops.Fren (st6.KStar g))
              (T₀.sys idx.castSucc) ((T₀.sys idx.castSucc).ψInv z') (st6.C_ren_g g) η)
            (ren_succ : RenStepCoreOut
              (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
              (towerRg S.NGammaVal (g + 1)) (st6.ops.Fren (st6.KStar g))
              (T₀.sys idx.succ) ((T₀.sys idx.succ).ψInv z') (st6.C_ren_g g) η)
            (sys_v : Tracked (towerRg S.NGammaVal (g + 1))
              (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
              (st6.KStar (g + 1)) (T₀.rank idx.castSucc) (idx.val + 1)),
            sys_v.toApproxSystemData = ren_v.pre.toApproxSystemData →
            sys_v.Λ = ren_v.pre.Λ →
            ¬ ren_succ.pre.SatisfiesX →
            IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (idx.val + 1)
              (st6.Ctow (g + 1)) st6.C_E_star st6.κ_star (Λ_d.take (idx.val + 1))
              ren_v.pre.ψ ren_succ.pre.ψ
              (ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ) (T₀.E idx) (T₀.E_inv idx)
              (T₀.Θ_L idx ∘ ren_v.Θ) (ren_v.ΘInv ∘ T₀.Θ_L_inv idx)
              (T₀.Θ_R idx ∘ ren_succ.Θ) (ren_succ.ΘInv ∘ T₀.Θ_R_inv idx)
              (T₀.γ idx) (T₀.κ idx) →
            IsTowerLinkTW3 (towerRg S.NGammaVal (g + 1)) (T₀.rank idx.castSucc) (idx.val + 1)
              (Λ_d.take (idx.val + 1)) ren_v.pre.rSys ren_succ.pre.rSys
              ren_v.pre.Pi ren_succ.pre.Pi
              (ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ) (T₀.γ idx) (T₀.κ idx) →
            ∀ (hv : idx.val + 1 ≤ 2 - S.q)
              (l : Fin (sys_v.toSec5Standing hv).candCount),
              (sys_v.toSec5Standing hv).candLam l =
                Λ_d[idx.val + 1]'(by rw [T₀.hΛ_d_len]; change idx.val + 1 < 2 - S.q + 1; omega) →
              ((sys_v.toSec5Standing hv).candMinSet l).Nonempty ∧
                ∀ j ∈ (sys_v.toSec5Standing hv).candMinSet l, j.val < l.val)
    (hc63 :
      let S := siegelBoundedStanding hDq
      let st6 := siegelStage6 hDq hI hcomp hlift hren hext4
      ∀ {g : ℕ}, g ≤ S.NGammaVal →
      ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
        {z₀' : Cn 2} (hz₀U : z₀' ∈ S.U₀) (hz₀f : z₀' ∈ frontier S.Ω),
        δ₀ ≤ deltaSix 2 S.q S.T (st6.KStar g).B →
        ∀ {p v : ℕ}
          (sys : ApproxBoundarySystem
            (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f) (st6.KStar g).B p v)
          (i : Fin 2),
          p + 1 ≤ i.val → i.val < v →
          |sys.rSys i 0| ≤
            sampleStage7Thresholds.C_63 *
              Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta sys.Λ)
                (listRecip 2 sys.Λ i / 2)) :
    constantOrder (siegelBoundedStanding hDq) :=
  (siegelStage6 hDq hI hcomp hlift hren hext4).toConstantOrder sampleStage7Thresholds
    { init_thr_sound := by
        intro z₀' hz₀' δ₀ hδ₀_pos hδ₀_lt hδ_le hδ_r0
        exact siegelStage3_isInitialStage4At hDq hz₀' hδ₀_pos hδ₀_lt
          (hδ_le.trans (by norm_num [sampleStage7Thresholds])) hδ_r0
      ext_thr_sound := hext7
      tail_sound := htail
      tr_sound := htr
      c63_sound := hc63 }

/-- End-to-end verification of `Stage3Data` (including `h_initShear_deg`), `ConstantOrderUpToStage6`
(`exists_thm73_step`), and `constantOrder` (`stage8Concl : ord.Stage8Concl`, `c87:aux:W7b-order`). -/
theorem siegelConstantOrder_checks (hDq : Dq W7a1.siegelR 0 1 < ⊤) (hI : interfaceW7a)
    (hcomp : IsNearIdCompConst 2 (siegelBoundedStanding hDq).T growingStage4Ops.C_comp)
    (hlift : IsLiftConst (siegelBoundedStanding hDq) growingStage4Ops.C_lift_fn)
    (hren : IsRenormalizeOps (siegelBoundedStanding hDq)
      growingStage4Ops.Fren growingStage4Ops.C_ren_fn growingStage4Ops.η_ren_fn)
    (hext4 : IsThm73Ops (siegelBoundedStanding hDq)
      growingStage4Ops.F73 growingStage4Ops.κ_fn growingStage4Ops.C_E_fn)
    (hext7 : ∀ K ∈ (siegelStage6 hDq hI hcomp hlift hren hext4).frakK,
      IsThm73OpsAt (siegelBoundedStanding hDq)
        growingStage4Ops.F73 growingStage4Ops.κ_fn growingStage4Ops.C_E_fn
        K (sampleStage7Thresholds.δ_73 K))
    (htail : (siegelStage6 hDq hI hcomp hlift hren hext4).IsTailDiscAt
      sampleStage7Thresholds.δ_tail)
    (htr :
      let S := siegelBoundedStanding hDq
      let st6 := siegelStage6 hDq hI hcomp hlift hren hext4
      ∀ {g : ℕ}, g < S.NGammaVal →
      ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1),
        δ₀ ≤ sampleStage7Thresholds.δ_tr g →
        δ₀ ≤ deltaSix 2 S.q S.T (st6.KStar g).B →
        δ₀ ≤ deltaSix 2 S.q S.T (st6.KStar (g + 1)).B →
        st6.Ctow (g + 1) * δ₀ ^ 2 ≤ 1 / (4 * ((S.NGammaVal : ℝ) + 1)) →
        st6.C_E_star * Real.rpow δ₀ (1 / (S.T : ℝ)) ≤ 1 / (16 * (2 : ℝ) ^ 3) →
        ∀ {z₀' : Cn 2} (hz₀V : z₀' ∈ st6.V) (hz₀f : z₀' ∈ frontier S.Ω)
          {Λ_d : _root_.List ℝ}
          (T₀ : Tower (st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f) g
            (st6.KStar g) (st6.Ctow g) st6.C_E_star st6.κ_star Λ_d)
          {z' : Cn 2} (hz'V : z' ∈ st6.V) (hz'f : z' ∈ frontier S.Ω),
          ‖z' - z₀'‖ <
            Real.rpow ((st6.standingDataAt hδ₀_pos hδ₀_lt z₀' hz₀V hz₀f).delta
              (seqPlus S.T Λ_d)) (1 / 2) →
          ∀ (idx : Fin (2 - S.q))
            {η : ℝ}
            (ren_v : RenStepCoreOut
              (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
              (towerRg S.NGammaVal (g + 1)) (st6.ops.Fren (st6.KStar g))
              (T₀.sys idx.castSucc) ((T₀.sys idx.castSucc).ψInv z') (st6.C_ren_g g) η)
            (ren_succ : RenStepCoreOut
              (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
              (towerRg S.NGammaVal (g + 1)) (st6.ops.Fren (st6.KStar g))
              (T₀.sys idx.succ) ((T₀.sys idx.succ).ψInv z') (st6.C_ren_g g) η)
            (sys_v : Tracked (towerRg S.NGammaVal (g + 1))
              (st6.standingDataAt hδ₀_pos hδ₀_lt z' hz'V hz'f)
              (st6.KStar (g + 1)) (T₀.rank idx.castSucc) (idx.val + 1)),
            sys_v.toApproxSystemData = ren_v.pre.toApproxSystemData →
            sys_v.Λ = ren_v.pre.Λ →
            ¬ ren_succ.pre.SatisfiesX →
            IsTowerLinkTW2 S.NGammaVal S.T (g + 1) (idx.val + 1)
              (st6.Ctow (g + 1)) st6.C_E_star st6.κ_star (Λ_d.take (idx.val + 1))
              ren_v.pre.ψ ren_succ.pre.ψ
              (ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ) (T₀.E idx) (T₀.E_inv idx)
              (T₀.Θ_L idx ∘ ren_v.Θ) (ren_v.ΘInv ∘ T₀.Θ_L_inv idx)
              (T₀.Θ_R idx ∘ ren_succ.Θ) (ren_succ.ΘInv ∘ T₀.Θ_R_inv idx)
              (T₀.γ idx) (T₀.κ idx) →
            IsTowerLinkTW3 (towerRg S.NGammaVal (g + 1)) (T₀.rank idx.castSucc) (idx.val + 1)
              (Λ_d.take (idx.val + 1)) ren_v.pre.rSys ren_succ.pre.rSys
              ren_v.pre.Pi ren_succ.pre.Pi
              (ren_v.ΘInv ∘ T₀.H idx ∘ ren_succ.Θ) (T₀.γ idx) (T₀.κ idx) →
            ∀ (hv : idx.val + 1 ≤ 2 - S.q)
              (l : Fin (sys_v.toSec5Standing hv).candCount),
              (sys_v.toSec5Standing hv).candLam l =
                Λ_d[idx.val + 1]'(by rw [T₀.hΛ_d_len]; change idx.val + 1 < 2 - S.q + 1; omega) →
              ((sys_v.toSec5Standing hv).candMinSet l).Nonempty ∧
                ∀ j ∈ (sys_v.toSec5Standing hv).candMinSet l, j.val < l.val)
    (hc63 :
      let S := siegelBoundedStanding hDq
      let st6 := siegelStage6 hDq hI hcomp hlift hren hext4
      ∀ {g : ℕ}, g ≤ S.NGammaVal →
      ∀ {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1)
        {z₀' : Cn 2} (hz₀U : z₀' ∈ S.U₀) (hz₀f : z₀' ∈ frontier S.Ω),
        δ₀ ≤ deltaSix 2 S.q S.T (st6.KStar g).B →
        ∀ {p v : ℕ}
          (sys : ApproxBoundarySystem
            (S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f) (st6.KStar g).B p v)
          (i : Fin 2),
          p + 1 ≤ i.val → i.val < v →
          |sys.rSys i 0| ≤
            sampleStage7Thresholds.C_63 *
              Real.rpow ((S.toStandingData hδ₀_pos hδ₀_lt z₀' hz₀U hz₀f).delta sys.Λ)
                (listRecip 2 sys.Λ i / 2)) :
    let S := siegelBoundedStanding hDq
    let st3 := siegelStage3 hDq
    let ord := siegelConstantOrder hDq hI hcomp hlift hren hext4 hext7 htail htr hc63
    IsPolyAutomorphism (st3.ψ₁ 0) ∧
    (∀ ν : Fin 2 → ℕ, S.T < midxAbs ν → wirt ν 0 (st3.initShearPoly 0) 0 = 0) ∧
    ord.δ₀_star ∈ Set.Ioo (0 : ℝ) 1 ∧
    S.z₀ ∈ ord.V ∧
    4 * ord.C_ren_g 0 * ord.C_lift_g 0 * Real.rpow ord.δ₀_star (1 / 4) ≤
      towerRg S.NGammaVal 0 - towerRg S.NGammaVal 1 ∧
    ord.Ctow 0 * ord.δ₀_star ^ 2 ≤ 1 / (4 * ((S.NGammaVal : ℝ) + 1)) ∧
    ord.C_E_star * Real.rpow ord.δ₀_star (1 / (S.T : ℝ)) ≤ 1 / (16 * (2 : ℝ) ^ 3) ∧
    ord.thr.C_63 * ord.δ₀_star ≤ 1 / 2 ∧
    ord.Stage8Concl := by
  intro S st3 ord
  have hz0 : (0 : Cn 2) ∈ Metric.closedBall S.z₀ st3.rad_U₁ ∩ frontier S.Ω :=
    ⟨Metric.mem_closedBall_self st3.hrad_U₁_pos.le, S.z₀_mem_frontier⟩
  have hδ_mem : ord.δ₀_star ∈ Set.Ioc (0 : ℝ) ord.δ₀_star := ⟨ord.δ₀_star_pos, le_rfl⟩
  have h0N : 0 ≤ S.NGammaVal := Nat.zero_le _
  exact ⟨st3.isPolyAutomorphism_ψ₁ hz0,
    fun ν hν => st3.wirt_initShearPoly_eq_zero hz0 hν 0,
    ord.hδ₀_star_mem,
    ord.z₀_mem_V,
    ord.ren_lift_le_quarter_step hδ_mem h0N,
    ord.ctow_sq_le hδ_mem h0N,
    ord.ce_rpow_le hδ_mem,
    ord.c63_mul_le_half hδ_mem,
    ord.stage8Concl⟩

end Catlin.Sanity.W7bc

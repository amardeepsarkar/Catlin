import Catlin.C83.W9c.IH

/-!
# Catlin.C83.W9c.AmpConstants

Euclidean unit-ball volume `V_{N'}` and unit-sphere area `S_{N'-1}`, `σ`-scaled multiplier constant
`C_A(τ)`, base-step constants `(C_v, C_b, C_{v0}, C_0)`, all 10 explicit step-constant families of
Convention 21.13 (`M*_s, C*_A(s), K_s, β*_s, Γ*_s, β_G, β_3, E*, C_{k,1..10}, A_k, C_k`), the
primary convention bundle `Catlin.C83.W9.ampConstants`, and the recursive amplification sequence
`ampSeqC` / `constCamp` of Proposition 21.19 (Convention 21.13, blueprint `c83:aux:W9-amp-constants`).

## Main declarations

* `unitBallVolRd d` (`V_d > 0`), `unitSphereAreaRd d` (`S_{d-1} = d V_d`, `> 0` for `1 ≤ d`),
  `multRhoOrder n s = 2 * n + ⌈s⌉₊`, and `multRhoConstCA n Λ₀ Ns τ` (`C_A(τ)` of
  `c83:aux:W9-mult-rho`), with proved Step 2 domination `multRhoConstCA_le_ampConstCAStar`
  (`c83:aux:W9-mult-rho-uniform` Step 2).
* Base-step constants `constCv`, `constCb`, `constCv0`, `constC0Amp` (`c83:aux:W9-amp-base`,
  `c83:aux:W9-amp-constants` (2), `c83:aux:W9-amplification`) and projections `ac.Cv`, `ac.Cb`,
  `ac.Cv0`, `ac.C0Amp` (`> 0`).
* Explicit step-constant functions `ampConstMStar`, `ampConstCAStar`, `ampConstKs`,
  `ampConstBetaStar`, `ampConstGammaAt`, `ampConstGammaStar`, `ampConstBetaG`, `ampConstBeta3`,
  `ampConstEStar`, `ampConstCk1`, `ampConstCk2`, `ampConstCk3`, `ampConstCk4`, `ampConstCk6`,
  `ampConstCk7`, `ampConstAk`, `ampConstCk8`, `ampConstCk9`, `ampConstCk10`, `ampConstCk`, with
  individual `≤ β*_s` and `≤ Γ*_s` dominance lemmas for every matrix/scalar in items (3) and (4).
* Primary blueprint node `Catlin.C83.W9.ampConstants ac k Cprev` (`[c83:aux:W9-amp-constants]`),
  valid for `1 ≤ k ≤ m` and `0 < Cprev`, with strict positivity of `Ks`, `Ck1`, `Ck2`, `Ck4`, `Ck6`,
  `Ak`, `Ck8`, `Ck9`, `Ck10`, `Ck`, plus recursive `ampSeqC ac k` (`C_0, …, C_m > 0`) and
  `constCamp ac` (`C_amp = max_{0 ≤ k ≤ m} C_k > 0`, `c83:aux:W9-amplification`).
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal BigOperators

namespace Catlin.C83.W9

/-! ## 1. Unit ball volume `V_d`, unit sphere area `S_{d-1}`, and `C_A(τ)` (`c83:aux:W9-mult-rho`) -/

section EuclideanSphereAndMultRhoConstants

/-- Volume `V_d` of the Euclidean unit ball in `ℝ^d` (`c83:aux:W9-mult-rho`,
`c83:aux:W9-amp-constants` (1)). -/
noncomputable def unitBallVolRd (d : ℕ) : ℝ :=
  MeasureTheory.volume.real (Metric.ball (0 : C87.TangentialSpace d) 1)

/-- Surface area `S_{d-1}` of the Euclidean unit sphere in `ℝ^d` (`c83:aux:W9-mult-rho`,
`c83:aux:W9-amp-constants` (1), `c83:thm:3` Step 8). -/
noncomputable def unitSphereAreaRd (d : ℕ) : ℝ :=
  (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace d)).toSphere.real Set.univ

theorem unitBallVolRd_pos (d : ℕ) : 0 < unitBallVolRd d := by
  unfold unitBallVolRd MeasureTheory.Measure.real
  have hpos : 0 < MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace d) 1) :=
    Metric.isOpen_ball.measure_pos MeasureTheory.volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
  exact ENNReal.toReal_pos hpos.ne' MeasureTheory.measure_ball_lt_top.ne

theorem unitSphereAreaRd_eq_mul_unitBallVolRd (d : ℕ) :
    unitSphereAreaRd d = (d : ℝ) * unitBallVolRd d := by
  unfold unitSphereAreaRd unitBallVolRd
  rw [MeasureTheory.Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]

theorem unitSphereAreaRd_pos {d : ℕ} (hd : 1 ≤ d) : 0 < unitSphereAreaRd d := by
  rw [unitSphereAreaRd_eq_mul_unitBallVolRd]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  exact mul_pos hd_pos (unitBallVolRd_pos d)

theorem unitSphereAreaRd_zero : unitSphereAreaRd 0 = 0 := by
  simp [unitSphereAreaRd_eq_mul_unitBallVolRd]

/-- Derivative order `N_s = 2n + ⌈s⌉₊` of `c83:aux:W9-mult-rho` and `c83:aux:W9-amp-constants` (1). -/
noncomputable def multRhoOrder (n : ℕ) (s : ℝ) : ℕ :=
  2 * n + Nat.ceil s

theorem multRhoOrder_mono (n : ℕ) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) :
    multRhoOrder n s₁ ≤ multRhoOrder n s₂ :=
  Nat.add_le_add_left (Nat.ceil_mono hs) (2 * n)

/-- Constant `C_A(τ) = V_{N'} Λ₀^{N'} S_{N'-1} (2π)^{-N'} (1 / (τ + N') + N'^{N_s / 2} / (N_s - τ - N'))`
of Lemma 21.6 (`c83:aux:W9-mult-rho`, with `N' = 2n - 1`). -/
noncomputable def multRhoConstCA (n : ℕ) (Λ₀ : ℝ) (Ns : ℕ) (τ : ℝ) : ℝ :=
  let N' : ℕ := 2 * n - 1
  unitBallVolRd N' * Λ₀ ^ N' * unitSphereAreaRd N' * ((2 * Real.pi) ^ N')⁻¹ *
    (1 / (τ + (N' : ℝ)) + (N' : ℝ) ^ ((Ns : ℝ) / 2 : ℝ) / ((Ns : ℝ) - τ - (N' : ℝ)))

/-- Uniform `C*_A(s) = V_{N'} Λ₀^{N'} S_{N'-1} (2π)^{-N'} (1 + N'^{(2n + ⌈s⌉) / 2})` of
Convention 21.13(1) (`c83:aux:W9-amp-constants` (1)). -/
noncomputable def ampConstCAStar (n : ℕ) (Λ₀ s : ℝ) : ℝ :=
  let N' : ℕ := 2 * n - 1
  unitBallVolRd N' * Λ₀ ^ N' * unitSphereAreaRd N' * ((2 * Real.pi) ^ N')⁻¹ *
    (1 + (N' : ℝ) ^ ((multRhoOrder n s : ℝ) / 2 : ℝ))

theorem ampConstCAStar_pos {n : ℕ} (hn : 1 ≤ n) {Λ₀ : ℝ} (hΛ₀ : 0 < Λ₀) (s : ℝ) :
    0 < ampConstCAStar n Λ₀ s := by
  unfold ampConstCAStar
  dsimp only
  have hN' : 1 ≤ 2 * n - 1 := by omega
  have hV : 0 < unitBallVolRd (2 * n - 1) := unitBallVolRd_pos _
  have hS : 0 < unitSphereAreaRd (2 * n - 1) := unitSphereAreaRd_pos hN'
  have hpi : 0 < (2 * Real.pi) ^ (2 * n - 1) := by positivity
  have hrp : 0 ≤ ((2 * n - 1 : ℕ) : ℝ) ^ ((multRhoOrder n s : ℝ) / 2 : ℝ) := by positivity
  positivity

/-- Step 2 of `c83:aux:W9-mult-rho-uniform`: for `1 ≤ n`, `0 ≤ Λ₀`, `0 ≤ s' ≤ s`, and
`τ ∈ {0, s'}`, `C_A(τ)` (at `N_{s'} = 2n + ⌈s'⌉₊`) is bounded by `C*_A(s)`. -/
theorem multRhoConstCA_le_ampConstCAStar {n : ℕ} (hn : 1 ≤ n) {Λ₀ s' s τ : ℝ}
    (hΛ₀ : 0 ≤ Λ₀) (hs'0 : 0 ≤ s') (hs's : s' ≤ s) (hτ : τ = 0 ∨ τ = s') :
    multRhoConstCA n Λ₀ (multRhoOrder n s') τ ≤ ampConstCAStar n Λ₀ s := by
  let N' : ℕ := 2 * n - 1
  have hN'_ge1 : 1 ≤ N' := by dsimp [N']; omega
  have hN'_real : (1 : ℝ) ≤ (N' : ℝ) := by exact_mod_cast hN'_ge1
  have hτ_nn : 0 ≤ τ := by rcases hτ with rfl | rfl <;> linarith
  have hτ_le_s' : τ ≤ s' := by rcases hτ with rfl | rfl <;> linarith
  have hτ_le_ceil : τ ≤ (Nat.ceil s' : ℝ) := hτ_le_s'.trans (Nat.le_ceil s')
  have hden1 : 1 ≤ τ + (N' : ℝ) := by linarith
  have h1_le : 1 / (τ + (N' : ℝ)) ≤ 1 := div_le_one_of_le₀ hden1 (by linarith)
  have hNs'_cast : (multRhoOrder n s' : ℝ) = (N' : ℝ) + 1 + (Nat.ceil s' : ℝ) := by
    have hEq : multRhoOrder n s' = N' + 1 + Nat.ceil s' := by
      dsimp [multRhoOrder, N']
      omega
    exact_mod_cast hEq
  have hden2 : 1 ≤ (multRhoOrder n s' : ℝ) - τ - (N' : ℝ) := by linarith
  have hexp_le : (multRhoOrder n s' : ℝ) / 2 ≤ (multRhoOrder n s : ℝ) / 2 := by
    have hm : (multRhoOrder n s' : ℝ) ≤ (multRhoOrder n s : ℝ) := by
      exact_mod_cast multRhoOrder_mono n hs's
    linarith
  have hrp_nn : 0 ≤ (N' : ℝ) ^ ((multRhoOrder n s' : ℝ) / 2 : ℝ) := by positivity
  have h2_le :
      (N' : ℝ) ^ ((multRhoOrder n s' : ℝ) / 2 : ℝ) /
          ((multRhoOrder n s' : ℝ) - τ - (N' : ℝ)) ≤
        (N' : ℝ) ^ ((multRhoOrder n s : ℝ) / 2 : ℝ) := by
    calc (N' : ℝ) ^ ((multRhoOrder n s' : ℝ) / 2 : ℝ) /
            ((multRhoOrder n s' : ℝ) - τ - (N' : ℝ))
        ≤ (N' : ℝ) ^ ((multRhoOrder n s' : ℝ) / 2 : ℝ) / 1 :=
          div_le_div_of_nonneg_left hrp_nn zero_lt_one hden2
      _ = (N' : ℝ) ^ ((multRhoOrder n s' : ℝ) / 2 : ℝ) := div_one _
      _ ≤ (N' : ℝ) ^ ((multRhoOrder n s : ℝ) / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN'_real hexp_le
  have hpref_nn :
      0 ≤ unitBallVolRd N' * Λ₀ ^ N' * unitSphereAreaRd N' * ((2 * Real.pi) ^ N')⁻¹ := by
    have := (unitBallVolRd_pos N').le
    have := (unitSphereAreaRd_pos hN'_ge1).le
    positivity
  unfold multRhoConstCA ampConstCAStar
  exact mul_le_mul_of_nonneg_left (add_le_add h1_le h2_le) hpref_nn

end EuclideanSphereAndMultRhoConstants

/-! ## 2. Base-step constants `(C_v, C_b, C_{v0}, C_0)` (`c83:aux:W9-amp-base`, `c83:aux:W9-amplification`) -/

section BaseStepConstants

/-- `C_v = 2 √q B M₁` (`c83:aux:W9-amp-base`). -/
noncomputable def constCv (q : ℕ) (B M1 : ℝ) : ℝ :=
  2 * Real.sqrt (q : ℝ) * B * M1

/-- `C_b = (C_sub (10 n B² M₁² + 1))^{1/2}` (`c83:aux:W9-amp-base`). -/
noncomputable def constCb (n : ℕ) (Csub B M1 : ℝ) : ℝ :=
  Real.sqrt (Csub * (10 * (n : ℝ) * B ^ 2 * M1 ^ 2 + 1))

/-- `C_{v0} = κ_-^{-1/2} C_v` (`c83:aux:W9-amp-constants` (2)). -/
noncomputable def constCv0 (kappaMinus Cv : ℝ) : ℝ :=
  (Real.sqrt kappaMinus)⁻¹ * Cv

/-- `C_0 = max(C_b, κ_-^{-1/2} C_v)` (`c83:aux:W9-amplification`). -/
noncomputable def constC0Amp (Cb Cv0 : ℝ) : ℝ :=
  max Cb Cv0

theorem inv_sqrt_eq_rpow_neg_half {x : ℝ} (hx : 0 ≤ x) :
    (Real.sqrt x)⁻¹ = x ^ (-(1 / 2 : ℝ)) := by
  rw [Real.rpow_neg hx, Real.sqrt_eq_rpow]

theorem constCv_pos {q : ℕ} (hq : 1 ≤ q) {B M1 : ℝ} (hB : 0 < B) (hM1 : 0 < M1) :
    0 < constCv q B M1 := by
  unfold constCv
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hsq : 0 < Real.sqrt (q : ℝ) := Real.sqrt_pos.mpr hq_pos
  positivity

theorem constCb_pos (n : ℕ) {Csub : ℝ} (hC : 0 < Csub) (B M1 : ℝ) :
    0 < constCb n Csub B M1 := by
  unfold constCb
  have h1 : 0 < 10 * (n : ℝ) * B ^ 2 * M1 ^ 2 + 1 := by
    have : 0 ≤ 10 * (n : ℝ) * B ^ 2 * M1 ^ 2 := by positivity
    linarith
  exact Real.sqrt_pos.mpr (mul_pos hC h1)

theorem constCv0_pos {kappaMinus Cv : ℝ} (hk : 0 < kappaMinus) (hCv : 0 < Cv) :
    0 < constCv0 kappaMinus Cv := by
  unfold constCv0
  have hsq : 0 < Real.sqrt kappaMinus := Real.sqrt_pos.mpr hk
  positivity

theorem constC0Amp_pos {Cb : ℝ} (hCb : 0 < Cb) (Cv0 : ℝ) :
    0 < constC0Amp Cb Cv0 :=
  hCb.trans_le (le_max_left _ _)

namespace admissibleConstants

variable {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ} (ac : admissibleConstants fs m)

/-- `C_v = 2 √q B M₁ > 0` (`c83:aux:W9-amp-base`). -/
noncomputable def Cv : ℝ :=
  constCv q ac.B (ac.M 1)

/-- `C_b = (C_sub (10 n B² M₁² + 1))^{1/2} > 0` (`c83:aux:W9-amp-base`). -/
noncomputable def Cb : ℝ :=
  constCb n fs.st.Csub ac.B (ac.M 1)

/-- `C_{v0} = κ_-^{-1/2} C_v > 0` (`c83:aux:W9-amp-constants` (2)). -/
noncomputable def Cv0 : ℝ :=
  constCv0 fs.st.kappaMinus ac.Cv

/-- Base amplification constant `C_0 = max(C_b, κ_-^{-1/2} C_v) > 0`
(`c83:aux:W9-amplification`). -/
noncomputable def C0Amp : ℝ :=
  constC0Amp ac.Cb ac.Cv0

theorem Cv_pos : 0 < ac.Cv :=
  constCv_pos fs.st.hq_pos ac.B_pos (ac.M_pos 1)

theorem Cb_pos : 0 < ac.Cb :=
  constCb_pos n fs.st.Csub_pos ac.B (ac.M 1)

theorem Cv0_pos : 0 < ac.Cv0 :=
  constCv0_pos fs.st.kappaMinus_pos ac.Cv_pos

theorem C0Amp_pos : 0 < ac.C0Amp :=
  constC0Amp_pos ac.Cb_pos ac.Cv0

end admissibleConstants

end BaseStepConstants

/-! ## 3. Step-constant formulas `(1)`–`(10)` of Convention 21.13 (`c83:aux:W9-amp-constants`) -/

section StepConstantFormulas

variable {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}

/-- `(1)` `M*_s := max_{N ≤ 2n + ⌈s⌉} M_N` (`c83:aux:W9-amp-constants` (1)). -/
noncomputable def ampConstMStar (M : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  finsetFoldMax (Finset.range (multRhoOrder n s + 1)) (M 0) M

theorem le_ampConstMStar (M : ℕ → ℝ) (n : ℕ) (s : ℝ) {N : ℕ} (hN : N ≤ multRhoOrder n s) :
    M N ≤ ampConstMStar M n s :=
  le_finsetFoldMax (Finset.mem_range.mpr (Nat.lt_succ_of_le hN)) (M 0) M

theorem ampConstMStar_pos {M : ℕ → ℝ} (hM : ∀ N, 0 < M N) (n : ℕ) (s : ℝ) :
    0 < ampConstMStar M n s :=
  (hM 0).trans_le (le_finsetFoldMax_init _ _ _)

/-- `(1)` `K_s := 2 d_{pq} 2^s M*_s C*_A(s)` (`c83:aux:W9-amp-constants` (1)). -/
noncomputable def ampConstKs (n p q : ℕ) (M : ℕ → ℝ) (Λ₀ s : ℝ) : ℝ :=
  2 * (dpqW9 n p q : ℝ) * (2 : ℝ) ^ s * ampConstMStar M n s * ampConstCAStar n Λ₀ s

theorem ampConstKs_pos (ac : admissibleConstants fs m) (s : ℝ) :
    0 < ampConstKs n p q ac.M ac.Lambda0 s := by
  unfold ampConstKs
  have hdpq : (0 : ℝ) < (dpqW9 n p q : ℝ) := by exact_mod_cast ac.dpq_pos
  have h2s : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hM : 0 < ampConstMStar ac.M n s := ampConstMStar_pos ac.M_pos n s
  have hCA : 0 < ampConstCAStar n ac.Lambda0 s :=
    ampConstCAStar_pos fs.st.S.hn ac.Lambda0_pos s
  positivity

/-- `(3)` `N^{(1)}_χ := a S₁ ∂_t χ + ∑_{i < 2n} D^{(1)}_i ∂_{y_i} χ`
(`c83:aux:W9-amp-constants` (3)). -/
noncomputable def ampMatrixNChi1 (ac : admissibleConstants fs m) :
    C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
  commSymbol1 fs.st.stdSys ac.ops ac.chi

/-- `(3)` `N^{(2)}_χ := a S₂ ∂_t χ + ∑_{i < 2n} D^{(2)}_i ∂_{y_i} χ`
(`c83:aux:W9-amp-constants` (3)). -/
noncomputable def ampMatrixNChi2 (ac : admissibleConstants fs m) :
    C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
  commSymbol2 fs.st.stdSys ac.ops ac.chi

/-- `(3)` `β*_s := max_{c ∈ 𝔉} β_s[c]` over the finite list `𝔉` of fixed matrices: identity
(in bidegrees `(p, q)` and `(p, q - 1)`), `A_i`, `∂_{y_i} A_i`, `A^♭_i`, `∂_{y_i} A^♭_i`
(`i : Fin (2 * n - 1)`), `A_0`, `A^♭_0`, `B_2`, `N^{(1)}_χ`, `N^{(2)}_χ`
(`c83:aux:W9-amp-constants` (3)). -/
noncomputable def ampConstBetaStar (ac : admissibleConstants fs m) (s : ℝ) : ℝ :=
  max (ac.betaBracketMatrix s (fun _ => (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ))) <|
  max (ac.betaBracketMatrix s
      (fun _ => (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ))) <|
  max (finsetFoldMax Finset.univ 0 fun i : Fin (2 * n - 1) =>
      ac.betaBracketMatrix s (ac.ops.A i)) <|
  max (finsetFoldMax Finset.univ 0 fun i : Fin (2 * n - 1) =>
      ac.betaBracketMatrix s (partialTangentialMatrix i (ac.ops.A i))) <|
  max (finsetFoldMax Finset.univ 0 fun i : Fin (2 * n - 1) =>
      ac.betaBracketMatrix s (ac.ops.AFlat i)) <|
  max (finsetFoldMax Finset.univ 0 fun i : Fin (2 * n - 1) =>
      ac.betaBracketMatrix s (partialTangentialMatrix i (ac.ops.AFlat i))) <|
  max (ac.betaBracketMatrix s ac.ops.A0) <|
  max (ac.betaBracketMatrix s ac.ops.AFlat0) <|
  max (ac.betaBracketMatrix s ac.ops.B2) <|
  max (ac.betaBracketMatrix s (ampMatrixNChi1 ac))
    (ac.betaBracketMatrix s (ampMatrixNChi2 ac))

theorem ampConstBetaStar_nonneg (ac : admissibleConstants fs m) (s : ℝ) :
    0 ≤ ampConstBetaStar ac s :=
  (ac.betaBracketMatrix_nonneg s _).trans (le_max_left _ _)

theorem le_ampConstBetaStar_id_pq (ac : admissibleConstants fs m) (s : ℝ) :
    ac.betaBracketMatrix s (fun _ => (1 : Matrix (FormIdx n p q) (FormIdx n p q) ℂ)) ≤
      ampConstBetaStar ac s :=
  le_max_left _ _

theorem le_ampConstBetaStar_id_pred (ac : admissibleConstants fs m) (s : ℝ) :
    ac.betaBracketMatrix s
        (fun _ => (1 : Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ)) ≤
      ampConstBetaStar ac s :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem le_ampConstBetaStar_A (ac : admissibleConstants fs m) (s : ℝ) (i : Fin (2 * n - 1)) :
    ac.betaBracketMatrix s (ac.ops.A i) ≤ ampConstBetaStar ac s :=
  (le_finsetFoldMax (Finset.mem_univ i) 0
      (fun j : Fin (2 * n - 1) => ac.betaBracketMatrix s (ac.ops.A j))).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem le_ampConstBetaStar_partial_A (ac : admissibleConstants fs m) (s : ℝ)
    (i : Fin (2 * n - 1)) :
    ac.betaBracketMatrix s (partialTangentialMatrix i (ac.ops.A i)) ≤ ampConstBetaStar ac s :=
  (le_finsetFoldMax (Finset.mem_univ i) 0
      (fun j : Fin (2 * n - 1) =>
        ac.betaBracketMatrix s (partialTangentialMatrix j (ac.ops.A j)))).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))

theorem le_ampConstBetaStar_AFlat (ac : admissibleConstants fs m) (s : ℝ) (i : Fin (2 * n - 1)) :
    ac.betaBracketMatrix s (ac.ops.AFlat i) ≤ ampConstBetaStar ac s :=
  (le_finsetFoldMax (Finset.mem_univ i) 0
      (fun j : Fin (2 * n - 1) => ac.betaBracketMatrix s (ac.ops.AFlat j))).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))))

theorem le_ampConstBetaStar_partial_AFlat (ac : admissibleConstants fs m) (s : ℝ)
    (i : Fin (2 * n - 1)) :
    ac.betaBracketMatrix s (partialTangentialMatrix i (ac.ops.AFlat i)) ≤
      ampConstBetaStar ac s :=
  (le_finsetFoldMax (Finset.mem_univ i) 0
      (fun j : Fin (2 * n - 1) =>
        ac.betaBracketMatrix s (partialTangentialMatrix j (ac.ops.AFlat j)))).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))

theorem le_ampConstBetaStar_A0 (ac : admissibleConstants fs m) (s : ℝ) :
    ac.betaBracketMatrix s ac.ops.A0 ≤ ampConstBetaStar ac s :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))))

theorem le_ampConstBetaStar_AFlat0 (ac : admissibleConstants fs m) (s : ℝ) :
    ac.betaBracketMatrix s ac.ops.AFlat0 ≤ ampConstBetaStar ac s :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))))))

theorem le_ampConstBetaStar_B2 (ac : admissibleConstants fs m) (s : ℝ) :
    ac.betaBracketMatrix s ac.ops.B2 ≤ ampConstBetaStar ac s :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))))

theorem le_ampConstBetaStar_NChi1 (ac : admissibleConstants fs m) (s : ℝ) :
    ac.betaBracketMatrix s (ampMatrixNChi1 ac) ≤ ampConstBetaStar ac s :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))))))

theorem le_ampConstBetaStar_NChi2 (ac : admissibleConstants fs m) (s : ℝ) :
    ac.betaBracketMatrix s (ampMatrixNChi2 ac) ≤ ampConstBetaStar ac s :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))))))))

/-- `(4)` Single-order maximum of `γ_{s, r}[c]` over
`c ∈ {D^{(l)}_0, D^{(l)}_i (i < 2n), a S_l, a, ∂_t a}` (`l = 1, 2`;
`c83:aux:W9-amp-constants` (4)). -/
noncomputable def ampConstGammaAt (ac : admissibleConstants fs m) (s r : ℝ) : ℝ :=
  max (ac.gammaBracketMatrix s r ac.ops.D1_0) <|
  max (ac.gammaBracketMatrix s r ac.ops.D2_0) <|
  max (finsetFoldMax Finset.univ 0 fun i : Fin (2 * n - 1) =>
      ac.gammaBracketMatrix s r (ac.ops.D1 i)) <|
  max (finsetFoldMax Finset.univ 0 fun i : Fin (2 * n - 1) =>
      ac.gammaBracketMatrix s r (ac.ops.D2 i)) <|
  max (ac.gammaBracketMatrix s r
      (fun y => (fs.st.stdSys.aFn y : ℂ) • normalMatrixS1 n p q)) <|
  max (ac.gammaBracketMatrix s r
      (fun y => (fs.st.stdSys.aFn y : ℂ) • normalMatrixS2 n p q)) <|
  max (ac.gammaBracketScalar s r (fun y => (fs.st.stdSys.aFn y : ℂ)))
    (ac.gammaBracketScalar s r (fun y => ((C87.partialNormal fs.st.stdSys.aFn y : ℝ) : ℂ)))

/-- `(4)` `Γ*_s := max_{r ∈ {0, -(k-1)ε, 1 - (k-1)ε}} max_c γ_{s, r}[c]`
(`c83:aux:W9-amp-constants` (4)). -/
noncomputable def ampConstGammaStar (ac : admissibleConstants fs m) (k : ℕ) (s : ℝ) : ℝ :=
  let r1 : ℝ := -(((k - 1 : ℕ) : ℝ) * fs.st.ε)
  let r2 : ℝ := 1 - ((k - 1 : ℕ) : ℝ) * fs.st.ε
  max (ampConstGammaAt ac s 0) (max (ampConstGammaAt ac s r1) (ampConstGammaAt ac s r2))

theorem ampConstGammaAt_nonneg (ac : admissibleConstants fs m) (s r : ℝ) :
    0 ≤ ampConstGammaAt ac s r :=
  (ac.gammaBracketMatrix_nonneg s r _).trans (le_max_left _ _)

theorem ampConstGammaStar_nonneg (ac : admissibleConstants fs m) (k : ℕ) (s : ℝ) :
    0 ≤ ampConstGammaStar ac k s :=
  (ampConstGammaAt_nonneg ac s 0).trans (le_max_left _ _)

theorem ampConstGammaAt_le_GammaStar (ac : admissibleConstants fs m) (k : ℕ) (s : ℝ) {r : ℝ}
    (hr : r = 0 ∨ r = -(((k - 1 : ℕ) : ℝ) * fs.st.ε) ∨
      r = 1 - ((k - 1 : ℕ) : ℝ) * fs.st.ε) :
    ampConstGammaAt ac s r ≤ ampConstGammaStar ac k s := by
  rcases hr with rfl | rfl | rfl
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem le_ampConstGammaAt_D1_0 (ac : admissibleConstants fs m) (s r : ℝ) :
    ac.gammaBracketMatrix s r ac.ops.D1_0 ≤ ampConstGammaAt ac s r :=
  le_max_left _ _

theorem le_ampConstGammaAt_D2_0 (ac : admissibleConstants fs m) (s r : ℝ) :
    ac.gammaBracketMatrix s r ac.ops.D2_0 ≤ ampConstGammaAt ac s r :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem le_ampConstGammaAt_D1 (ac : admissibleConstants fs m) (s r : ℝ) (i : Fin (2 * n - 1)) :
    ac.gammaBracketMatrix s r (ac.ops.D1 i) ≤ ampConstGammaAt ac s r :=
  (le_finsetFoldMax (Finset.mem_univ i) 0
      (fun j : Fin (2 * n - 1) => ac.gammaBracketMatrix s r (ac.ops.D1 j))).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

theorem le_ampConstGammaAt_D2 (ac : admissibleConstants fs m) (s r : ℝ) (i : Fin (2 * n - 1)) :
    ac.gammaBracketMatrix s r (ac.ops.D2 i) ≤ ampConstGammaAt ac s r :=
  (le_finsetFoldMax (Finset.mem_univ i) 0
      (fun j : Fin (2 * n - 1) => ac.gammaBracketMatrix s r (ac.ops.D2 j))).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))

theorem le_ampConstGammaAt_aS1 (ac : admissibleConstants fs m) (s r : ℝ) :
    ac.gammaBracketMatrix s r (fun y => (fs.st.stdSys.aFn y : ℂ) • normalMatrixS1 n p q) ≤
      ampConstGammaAt ac s r :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))))

theorem le_ampConstGammaAt_aS2 (ac : admissibleConstants fs m) (s r : ℝ) :
    ac.gammaBracketMatrix s r (fun y => (fs.st.stdSys.aFn y : ℂ) • normalMatrixS2 n p q) ≤
      ampConstGammaAt ac s r :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))

theorem le_ampConstGammaAt_aFn (ac : admissibleConstants fs m) (s r : ℝ) :
    ac.gammaBracketScalar s r (fun y => (fs.st.stdSys.aFn y : ℂ)) ≤ ampConstGammaAt ac s r :=
  (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))))

theorem le_ampConstGammaAt_partialNormal_aFn (ac : admissibleConstants fs m) (s r : ℝ) :
    ac.gammaBracketScalar s r (fun y => ((C87.partialNormal fs.st.stdSys.aFn y : ℝ) : ℂ)) ≤
      ampConstGammaAt ac s r :=
  (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))))))

/-- `(4)` `β_G := β_ε[χ κ̃]` (`c83:aux:W9-amp-constants` (4)). -/
noncomputable def ampConstBetaG (ac : admissibleConstants fs m) : ℝ :=
  ac.betaBracketScalar fs.st.ε (fun y => ((ac.chi y * fs.st.stdSys.tildeKappa y : ℝ) : ℂ))

/-- `(4)` `N_3^{(1)} := [𝒟₁, χ κ̃]` (`c83:aux:W9-amp-constants` (4)). -/
noncomputable def ampMatrixN3_1 (ac : admissibleConstants fs m) :
    C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
  commSymbol1 fs.st.stdSys ac.ops (fun y => ac.chi y * fs.st.stdSys.tildeKappa y)

/-- `(4)` `N_3^{(2)} := [𝒟₂, χ κ̃]` (`c83:aux:W9-amp-constants` (4)). -/
noncomputable def ampMatrixN3_2 (ac : admissibleConstants fs m) :
    C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
  commSymbol2 fs.st.stdSys ac.ops (fun y => ac.chi y * fs.st.stdSys.tildeKappa y)

/-- `(4)` `β_3 := max_{l = 1, 2} β_ε[N_3^{(l)}]` (`c83:aux:W9-amp-constants` (4)). -/
noncomputable def ampConstBeta3 (ac : admissibleConstants fs m) : ℝ :=
  max (ac.betaBracketMatrix fs.st.ε (ampMatrixN3_1 ac))
    (ac.betaBracketMatrix fs.st.ε (ampMatrixN3_2 ac))

theorem ampConstBetaG_nonneg (ac : admissibleConstants fs m) : 0 ≤ ampConstBetaG ac :=
  ac.betaBracketScalar_nonneg _ _

theorem ampConstBeta3_nonneg (ac : admissibleConstants fs m) : 0 ≤ ampConstBeta3 ac :=
  (ac.betaBracketMatrix_nonneg _ _).trans (le_max_left _ _)

/-- `(5)` Single-exponent term `(1 + 2^{|a| / 2} β_a(χ)) |s| 2^{(|s-1| + |a|) / 2} γ_{s, a}(θ)`
of `E*` (`c83:aux:W9-amp-constants` (5)). -/
noncomputable def ampConstEAt (ac : admissibleConstants fs m) (s a : ℝ) : ℝ :=
  (1 + (2 : ℝ) ^ (|a| / 2 : ℝ) * multBeta a (fun y => (ac.chi y : ℂ))) *
    |s| * (2 : ℝ) ^ ((|s - 1| + |a|) / 2 : ℝ) *
    commGamma s a (fun y => (ac.theta y : ℂ))

/-- `(5)` `E* := max_{a ∈ {0, ε}} (1 + 2^{|a| / 2} β_a(χ)) |s| 2^{(|s-1| + |a|) / 2} γ_{s, a}(θ)`
(`c83:aux:W9-amp-constants` (5)). -/
noncomputable def ampConstEStar (ac : admissibleConstants fs m) (s : ℝ) : ℝ :=
  max (ampConstEAt ac s 0) (ampConstEAt ac s fs.st.ε)

theorem ampConstEAt_nonneg (ac : admissibleConstants fs m) (s a : ℝ) :
    0 ≤ ampConstEAt ac s a := by
  unfold ampConstEAt
  have := multBeta_nonneg a (fun y => (ac.chi y : ℂ))
  have := commGamma_nonneg s a (fun y => (ac.theta y : ℂ))
  positivity

theorem ampConstEStar_nonneg (ac : admissibleConstants fs m) (s : ℝ) :
    0 ≤ ampConstEStar ac s :=
  (ampConstEAt_nonneg ac s 0).trans (le_max_left _ _)

/-- `(6)` `C_{k, 1} := K_s (C_{k-1} + κ_-^{-1/2} + C_{v0})`. -/
noncomputable def ampConstCk1 (Ks Cprev kappaMinus Cv0 : ℝ) : ℝ :=
  Ks * (Cprev + (Real.sqrt kappaMinus)⁻¹ + Cv0)

/-- `(6)` `C_{k, 2} := C_{k, 1} + d_{pq} M_0 (κ_-^{-1/2} + C_{v0})`. -/
noncomputable def ampConstCk2 (Ck1 : ℝ) (dpq : ℕ) (M0 kappaMinus Cv0 : ℝ) : ℝ :=
  Ck1 + (dpq : ℝ) * M0 * ((Real.sqrt kappaMinus)⁻¹ + Cv0)

/-- `(6)` `C_{k, 3} := β*_s C_{k, 1}`. -/
noncomputable def ampConstCk3 (betaStar Ck1 : ℝ) : ℝ :=
  betaStar * Ck1

/-- `(6)` `C_{k, 4} := 2n C_{k, 2} + 4n C_{k, 3}`. -/
noncomputable def ampConstCk4 (n : ℕ) (Ck2 Ck3 : ℝ) : ℝ :=
  2 * (n : ℝ) * Ck2 + 4 * (n : ℝ) * Ck3

/-- `(7)` `C_{k, 6} := β*_s C_{k, 3} + C_{k, 2} + Γ*_s (2n C_{k, 3} + C_{k, 4})`. -/
noncomputable def ampConstCk6 (n : ℕ) (betaStar GammaStar Ck2 Ck3 Ck4 : ℝ) : ℝ :=
  betaStar * Ck3 + Ck2 + GammaStar * (2 * (n : ℝ) * Ck3 + Ck4)

/-- `(8)` `C_{k, 7} := β_G (C_{k, 2} + (2n + 1) Γ*_s C_{k, 3} + Γ*_s C_{k, 4}) + β_3 C_{k, 3}`. -/
noncomputable def ampConstCk7 (n : ℕ) (betaG beta3 GammaStar Ck2 Ck3 Ck4 : ℝ) : ℝ :=
  betaG * (Ck2 + (2 * (n : ℝ) + 1) * GammaStar * Ck3 + GammaStar * Ck4) + beta3 * Ck3

/-- `(9)` `A_k := (C_sub κ_+ (2 C_{k, 6}² + C_{k, 3}²))^{1/2}`. -/
noncomputable def ampConstAk (Csub kappaPlus Ck6 Ck3 : ℝ) : ℝ :=
  Real.sqrt (Csub * kappaPlus * (2 * Ck6 ^ 2 + Ck3 ^ 2))

/-- `(9)` `C_{k, 8} := (2 A_k² + 4 C_sub² C_{k, 7}²)^{1/2}`. -/
noncomputable def ampConstCk8 (Ak Csub Ck7 : ℝ) : ℝ :=
  Real.sqrt (2 * Ak ^ 2 + 4 * Csub ^ 2 * Ck7 ^ 2)

/-- `(9)` `C_{k, 9} := (κ_+ C_{k, 6}² + 2 C_{k, 7} C_{k, 8})^{1/2}`. -/
noncomputable def ampConstCk9 (kappaPlus Ck6 Ck7 Ck8 : ℝ) : ℝ :=
  Real.sqrt (kappaPlus * Ck6 ^ 2 + 2 * Ck7 * Ck8)

/-- `(9)` `C_{k, 10} := C_{k, 9} + κ_+^{1/2} C_{k, 6}`. -/
noncomputable def ampConstCk10 (Ck9 kappaPlus Ck6 : ℝ) : ℝ :=
  Ck9 + Real.sqrt kappaPlus * Ck6

/-- `(10)` `C_k := max(C_{k, 8} + E* C_{k, 3}, κ_-^{-1/2} C_{k, 10} + E* C_{k, 3})`. -/
noncomputable def ampConstCk (Ck8 EStar Ck3 kappaMinus Ck10 : ℝ) : ℝ :=
  max (Ck8 + EStar * Ck3) ((Real.sqrt kappaMinus)⁻¹ * Ck10 + EStar * Ck3)

/-- Total functional step map `(k, C_{k-1}) ↦ C_k` of Convention 21.13
(`c83:aux:W9-amp-constants`). -/
noncomputable def ampStepConst (ac : admissibleConstants fs m) (k : ℕ) (Cprev : ℝ) : ℝ :=
  let s : ℝ := (k : ℝ) * fs.st.ε
  let Ks := ampConstKs n p q ac.M ac.Lambda0 s
  let betaStar := ampConstBetaStar ac s
  let GammaStar := ampConstGammaStar ac k s
  let betaG := ampConstBetaG ac
  let beta3 := ampConstBeta3 ac
  let EStar := ampConstEStar ac s
  let Ck1 := ampConstCk1 Ks Cprev fs.st.kappaMinus ac.Cv0
  let Ck2 := ampConstCk2 Ck1 ac.dpq (ac.M 0) fs.st.kappaMinus ac.Cv0
  let Ck3 := ampConstCk3 betaStar Ck1
  let Ck4 := ampConstCk4 n Ck2 Ck3
  let Ck6 := ampConstCk6 n betaStar GammaStar Ck2 Ck3 Ck4
  let Ck7 := ampConstCk7 n betaG beta3 GammaStar Ck2 Ck3 Ck4
  let Ak := ampConstAk fs.st.Csub fs.st.kappaPlus Ck6 Ck3
  let Ck8 := ampConstCk8 Ak fs.st.Csub Ck7
  let Ck9 := ampConstCk9 fs.st.kappaPlus Ck6 Ck7 Ck8
  let Ck10 := ampConstCk10 Ck9 fs.st.kappaPlus Ck6
  ampConstCk Ck8 EStar Ck3 fs.st.kappaMinus Ck10

theorem ampStepConst_pos (ac : admissibleConstants fs m) (k : ℕ) {Cprev : ℝ}
    (hCprev : 0 < Cprev) :
    0 < ampStepConst ac k Cprev := by
  dsimp only [ampStepConst]
  set s : ℝ := (k : ℝ) * fs.st.ε
  have hKs : 0 < ampConstKs n p q ac.M ac.Lambda0 s := ampConstKs_pos ac s
  have hbeta : 0 ≤ ampConstBetaStar ac s := ampConstBetaStar_nonneg ac s
  have hGamma : 0 ≤ ampConstGammaStar ac k s := ampConstGammaStar_nonneg ac k s
  have hbetaG : 0 ≤ ampConstBetaG ac := ampConstBetaG_nonneg ac
  have hbeta3 : 0 ≤ ampConstBeta3 ac := ampConstBeta3_nonneg ac
  have hE : 0 ≤ ampConstEStar ac s := ampConstEStar_nonneg ac s
  have hkMinus : 0 < Real.sqrt fs.st.kappaMinus := Real.sqrt_pos.mpr fs.st.kappaMinus_pos
  have hkPlus : 0 < fs.st.kappaPlus := fs.st.kappaPlus_pos
  have hCsub : 0 < fs.st.Csub := fs.st.Csub_pos
  have hCv0 : 0 < ac.Cv0 := ac.Cv0_pos
  have hdpq : (0 : ℝ) < (ac.dpq : ℝ) := by exact_mod_cast ac.dpq_pos
  have hM0 : 0 < ac.M 0 := ac.M_pos 0
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast fs.st.S.hn
  set Ck1 := ampConstCk1 (ampConstKs n p q ac.M ac.Lambda0 s) Cprev fs.st.kappaMinus ac.Cv0
  have hCk1 : 0 < Ck1 := by dsimp [Ck1, ampConstCk1]; positivity
  set Ck2 := ampConstCk2 Ck1 ac.dpq (ac.M 0) fs.st.kappaMinus ac.Cv0
  have hCk2 : 0 < Ck2 := by dsimp [Ck2, ampConstCk2]; positivity
  set Ck3 := ampConstCk3 (ampConstBetaStar ac s) Ck1
  have hCk3 : 0 ≤ Ck3 := by dsimp [Ck3, ampConstCk3]; positivity
  set Ck4 := ampConstCk4 n Ck2 Ck3
  have hCk4 : 0 < Ck4 := by dsimp [Ck4, ampConstCk4]; positivity
  set Ck6 := ampConstCk6 n (ampConstBetaStar ac s) (ampConstGammaStar ac k s) Ck2 Ck3 Ck4
  have hCk6 : 0 < Ck6 := by dsimp [Ck6, ampConstCk6]; positivity
  set Ck7 := ampConstCk7 n (ampConstBetaG ac) (ampConstBeta3 ac)
    (ampConstGammaStar ac k s) Ck2 Ck3 Ck4
  have hCk7 : 0 ≤ Ck7 := by dsimp [Ck7, ampConstCk7]; positivity
  set Ak := ampConstAk fs.st.Csub fs.st.kappaPlus Ck6 Ck3
  have hAk : 0 < Ak := by
    dsimp [Ak, ampConstAk]
    exact Real.sqrt_pos.mpr (by positivity)
  set Ck8 := ampConstCk8 Ak fs.st.Csub Ck7
  have hCk8 : 0 < Ck8 := by
    dsimp [Ck8, ampConstCk8]
    exact Real.sqrt_pos.mpr (by positivity)
  have hleft : 0 < Ck8 + ampConstEStar ac s * Ck3 := by positivity
  exact hleft.trans_le (le_max_left _ _)

end StepConstantFormulas

/-! ## 4. Primary node `ampConstants` (`c83:aux:W9-amp-constants`) and recursive `constCamp` -/

/-- [c83:aux:W9-amp-constants] Bundled inductive-step constants `(1)`–`(10)` for `1 ≤ k ≤ m`,
`s := k ε`, and `C_{k-1} > 0` under `ac : admissibleConstants fs m`, syntactically independent of
`σ` (Convention 21.13). -/
structure ampConstants {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    (ac : admissibleConstants fs m) (k : ℕ) (Cprev : ℝ) : Type where
  one_le_k : 1 ≤ k
  k_le_m : k ≤ m
  Cprev_pos : 0 < Cprev

/-- UpperCamelCase alias for `Catlin.C83.W9.ampConstants`. -/
abbrev AmpConstants {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
    (ac : admissibleConstants fs m) (k : ℕ) (Cprev : ℝ) :=
  ampConstants ac k Cprev

namespace ampConstants

variable {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ}
  {ac : admissibleConstants fs m} {k : ℕ} {Cprev : ℝ} (c : ampConstants ac k Cprev)

/-- `s := k ε > 0`. -/
noncomputable def s (_ : ampConstants ac k Cprev) : ℝ :=
  (k : ℝ) * fs.st.ε

theorem s_pos : 0 < c.s := by
  unfold s
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast c.one_le_k
  exact mul_pos hk fs.st.ε_pos

/-- `(1)` `M*_s`. -/
noncomputable def MStar : ℝ :=
  ampConstMStar ac.M n c.s

/-- `(1)` `C*_A(s)`. -/
noncomputable def CAStar : ℝ :=
  ampConstCAStar n ac.Lambda0 c.s

/-- `(1)` `K_s`. -/
noncomputable def Ks : ℝ :=
  ampConstKs n p q ac.M ac.Lambda0 c.s

/-- `(2)` `C_{v0} = κ_-^{-1/2} C_v`. -/
noncomputable def Cv0 (_ : ampConstants ac k Cprev) : ℝ :=
  ac.Cv0

/-- `(3)` `β*_s`. -/
noncomputable def betaStar : ℝ :=
  ampConstBetaStar ac c.s

/-- `(4)` `Γ*_s`. -/
noncomputable def GammaStar : ℝ :=
  ampConstGammaStar ac k c.s

/-- `(4)` `β_G`. -/
noncomputable def betaG (_ : ampConstants ac k Cprev) : ℝ :=
  ampConstBetaG ac

/-- `(4)` `β_3`. -/
noncomputable def beta3 (_ : ampConstants ac k Cprev) : ℝ :=
  ampConstBeta3 ac

/-- `(5)` `E*`. -/
noncomputable def EStar : ℝ :=
  ampConstEStar ac c.s

/-- `(6)` `C_{k, 1}`. -/
noncomputable def Ck1 : ℝ :=
  ampConstCk1 c.Ks Cprev fs.st.kappaMinus c.Cv0

/-- `(6)` `C_{k, 2}`. -/
noncomputable def Ck2 : ℝ :=
  ampConstCk2 c.Ck1 ac.dpq (ac.M 0) fs.st.kappaMinus c.Cv0

/-- `(6)` `C_{k, 3}`. -/
noncomputable def Ck3 : ℝ :=
  ampConstCk3 c.betaStar c.Ck1

/-- `(6)` `C_{k, 4}`. -/
noncomputable def Ck4 : ℝ :=
  ampConstCk4 n c.Ck2 c.Ck3

/-- `(7)` `C_{k, 6}`. -/
noncomputable def Ck6 : ℝ :=
  ampConstCk6 n c.betaStar c.GammaStar c.Ck2 c.Ck3 c.Ck4

/-- `(8)` `C_{k, 7}`. -/
noncomputable def Ck7 : ℝ :=
  ampConstCk7 n c.betaG c.beta3 c.GammaStar c.Ck2 c.Ck3 c.Ck4

/-- `(9)` `A_k`. -/
noncomputable def Ak : ℝ :=
  ampConstAk fs.st.Csub fs.st.kappaPlus c.Ck6 c.Ck3

/-- `(9)` `C_{k, 8}`. -/
noncomputable def Ck8 : ℝ :=
  ampConstCk8 c.Ak fs.st.Csub c.Ck7

/-- `(9)` `C_{k, 9}`. -/
noncomputable def Ck9 : ℝ :=
  ampConstCk9 fs.st.kappaPlus c.Ck6 c.Ck7 c.Ck8

/-- `(9)` `C_{k, 10}`. -/
noncomputable def Ck10 : ℝ :=
  ampConstCk10 c.Ck9 fs.st.kappaPlus c.Ck6

/-- `(10)` `C_k`. -/
noncomputable def Ck : ℝ :=
  ampConstCk c.Ck8 c.EStar c.Ck3 fs.st.kappaMinus c.Ck10

theorem Ck_eq_ampStepConst : c.Ck = ampStepConst ac k Cprev :=
  rfl

theorem Ks_pos : 0 < c.Ks :=
  ampConstKs_pos ac c.s

theorem Ck1_pos : 0 < c.Ck1 := by
  unfold Ck1 ampConstCk1 Cv0
  have := c.Ks_pos
  have := c.Cprev_pos
  have := Real.sqrt_pos.mpr fs.st.kappaMinus_pos
  have := ac.Cv0_pos
  positivity

theorem Ck2_pos : 0 < c.Ck2 := by
  unfold Ck2 ampConstCk2 Cv0
  have := c.Ck1_pos
  have : (0 : ℝ) < (ac.dpq : ℝ) := by exact_mod_cast ac.dpq_pos
  have := ac.M_pos 0
  have := Real.sqrt_pos.mpr fs.st.kappaMinus_pos
  have := ac.Cv0_pos
  positivity

theorem Ck1_le_Ck2 : c.Ck1 ≤ c.Ck2 := by
  unfold Ck2 ampConstCk2 Cv0
  have : 0 ≤ (ac.dpq : ℝ) * ac.M 0 * ((Real.sqrt fs.st.kappaMinus)⁻¹ + ac.Cv0) := by
    have := (ac.M_pos 0).le
    have := ac.Cv0_pos.le
    positivity
  linarith

theorem Ck3_nonneg : 0 ≤ c.Ck3 :=
  mul_nonneg (ampConstBetaStar_nonneg ac c.s) c.Ck1_pos.le

theorem Ck4_pos : 0 < c.Ck4 := by
  unfold Ck4 ampConstCk4
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast fs.st.S.hn
  have := c.Ck2_pos
  have := c.Ck3_nonneg
  positivity

theorem Ck6_pos : 0 < c.Ck6 := by
  unfold Ck6 ampConstCk6
  have := ampConstBetaStar_nonneg ac c.s
  have := ampConstGammaStar_nonneg ac k c.s
  have := c.Ck2_pos
  have := c.Ck3_nonneg
  have := c.Ck4_pos
  positivity

theorem Ck7_nonneg : 0 ≤ c.Ck7 := by
  unfold Ck7 ampConstCk7 betaG beta3
  have := ampConstBetaG_nonneg ac
  have := ampConstBeta3_nonneg ac
  have := ampConstGammaStar_nonneg ac k c.s
  have := c.Ck2_pos.le
  have := c.Ck3_nonneg
  have := c.Ck4_pos.le
  positivity

theorem Ak_pos : 0 < c.Ak := by
  unfold Ak ampConstAk
  have := fs.st.Csub_pos
  have := fs.st.kappaPlus_pos
  have := c.Ck6_pos
  exact Real.sqrt_pos.mpr (by positivity)

theorem Ck8_pos : 0 < c.Ck8 := by
  unfold Ck8 ampConstCk8
  have := c.Ak_pos
  exact Real.sqrt_pos.mpr (by positivity)

theorem Ck9_pos : 0 < c.Ck9 := by
  unfold Ck9 ampConstCk9
  have := fs.st.kappaPlus_pos
  have := c.Ck6_pos
  have := c.Ck7_nonneg
  have := c.Ck8_pos
  exact Real.sqrt_pos.mpr (by positivity)

theorem Ck10_pos : 0 < c.Ck10 := by
  unfold Ck10 ampConstCk10
  have := c.Ck9_pos
  have := Real.sqrt_pos.mpr fs.st.kappaPlus_pos
  have := c.Ck6_pos
  positivity

theorem Ck_pos : 0 < c.Ck := by
  rw [c.Ck_eq_ampStepConst]
  exact ampStepConst_pos ac k c.Cprev_pos

end ampConstants

/-! ### Recursive amplification sequence `C_0, …, C_m` and `C_amp` (`c83:aux:W9-amplification`) -/

section RecursiveAmplificationSequence

variable {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ} (ac : admissibleConstants fs m)

/-- Recursive sequence `C_0 := ac.C0Amp` and `C_{k+1} := ampStepConst ac (k + 1) C_k` of
Proposition 21.19 (`c83:aux:W9-amplification`). -/
noncomputable def ampSeqC : ℕ → ℝ
  | 0 => ac.C0Amp
  | k + 1 => ampStepConst ac (k + 1) (ampSeqC k)

@[simp] theorem ampSeqC_zero : ampSeqC ac 0 = ac.C0Amp :=
  rfl

@[simp] theorem ampSeqC_succ (k : ℕ) :
    ampSeqC ac (k + 1) = ampStepConst ac (k + 1) (ampSeqC ac k) :=
  rfl

theorem ampSeqC_pos : ∀ k : ℕ, 0 < ampSeqC ac k
  | 0 => ac.C0Amp_pos
  | k + 1 => ampStepConst_pos ac (k + 1) (ampSeqC_pos k)

/-- Step bundle `ampConstants ac k (ampSeqC ac (k - 1))` for `1 ≤ k ≤ m`
(`c83:aux:W9-amplification` Step 3). -/
def ampConstantsOfStep {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    ampConstants ac k (ampSeqC ac (k - 1)) :=
  ⟨hk1, hkm, ampSeqC_pos ac (k - 1)⟩

theorem ampConstantsOfStep_Ck {k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    (ampConstantsOfStep ac hk1 hkm).Ck = ampSeqC ac k := by
  cases k with
  | zero => omega
  | succ j => rfl

/-- Admissible amplification constant `C_amp := max_{0 ≤ k ≤ m} C_k > 0`
(`c83:aux:W9-amplification`, `c83:thm:3` Step 12). -/
noncomputable def constCamp : ℝ :=
  finsetFoldMax (Finset.range (m + 1)) (ampSeqC ac 0) (ampSeqC ac)

theorem ampSeqC_le_constCamp {k : ℕ} (hk : k ≤ m) :
    ampSeqC ac k ≤ constCamp ac :=
  le_finsetFoldMax (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) _ _

theorem constCamp_pos : 0 < constCamp ac :=
  (ampSeqC_pos ac 0).trans_le (le_finsetFoldMax_init _ _ _)

end RecursiveAmplificationSequence

/-! ## 5. Degenerate-case emptiness checks -/

section DegenerateCases

variable {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ} (ac : admissibleConstants fs m)

theorem isEmpty_ampConstants_zero_k (Cprev : ℝ) : IsEmpty (ampConstants ac 0 Cprev) :=
  ⟨fun c => Nat.not_succ_le_zero 0 c.one_le_k⟩

theorem isEmpty_ampConstants_gt_m {k : ℕ} (hk : m < k) (Cprev : ℝ) :
    IsEmpty (ampConstants ac k Cprev) :=
  ⟨fun c => not_le_of_gt hk c.k_le_m⟩

theorem isEmpty_ampConstants_nonpos_Cprev (k : ℕ) {Cprev : ℝ} (hC : Cprev ≤ 0) :
    IsEmpty (ampConstants ac k Cprev) :=
  ⟨fun c => not_lt_of_ge hC c.Cprev_pos⟩

end DegenerateCases

end Catlin.C83.W9

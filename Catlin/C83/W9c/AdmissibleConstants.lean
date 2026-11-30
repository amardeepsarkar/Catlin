import Catlin.C83.W9b.Small
import Catlin.C83.W9c.SigmaClass
import Catlin.C87.W5d.Thm22Setup

/-!
# Catlin.C83.W9c.AdmissibleConstants

Admissible constants, normal-algebra constant matrices `(S₁, S₂)` and smooth coefficient bundles,
Fourier multiplier and commutator seminorms `β_m(b)`, `γ_{s,m}(b)` and brackets `β_m[c]`,
`γ_{s,m}[c]`, fixed nested smooth cutoffs `(θ, χ, χ̃)`, and the primary convention bundle
`Catlin.C83.W9.admissibleConstants` (Convention 21.7, blueprint `c83:aux:W9-admissible-const`).

## Main declarations

* Basic admissible quantities: `dpqW9 n p q = n.choose p * max (if 1 ≤ q then n.choose (q - 1) else 0) (max (n.choose q) (n.choose (q + 1)))`, `constLambda0 LPsi RS =
  max 1 (LPsi * RS)`, and `constBFrame st` (`B = (sup_{Ψ(closedBall 0 (R₀/2))} ∑_{j,i} |b_{ji}|²)^{1/2}`,
  proved `> 0` in `constBFrame_pos`).
* Constant normal-component matrices `normalMatrixS1`, `normalMatrixS2` (`c83:aux:W9-normal-algebra` (1)),
  with proved normal-component vanishing (`mulVec_normalMatrixS2_eq_zero_of_normal_zero`) and `ℓ²`
  contractions (`sum_norm_sq_mulVec_normalMatrixS1_le`, `sum_norm_sq_mulVec_normalMatrixS2_le`, for
  `c83:aux:W9-amp-commutators` Step 6 and `c83:aux:W9-amp-pairing` Steps 6 & 11),
  together with `NormalAlgebraMatrixData` (`D^{(1,2)}, A, B_{1,2}, A^♭`).
* Seminorms `multBetaENN`, `multBeta`, `multBetaMatrix` (`β_m`), `commGammaENN`, `commGamma`,
  `commGammaMatrix` (`γ_{s,m}`), and Bessel commutator `commBessel s b h = [Λ^s, b] h`
  (`c83:aux:W9-mult-fixed`, `c83:aux:W9-commutator`).
* Primary blueprint node `Catlin.C83.W9.admissibleConstants fs m` (`[c83:aux:W9-admissible-const]`),
  syntactically `σ`-independent, with constructive Urysohn builder `exists_fixedCutoffs` /
  `admissibleConstants.mkDefault`, bracket projections `betaBracketScalar`, `betaBracketMatrix`,
  `gammaBracketScalar`, `gammaBracketMatrix`, Fermat's vanishing `partialNormal_tildeChi_eq_zero_of_eq_one`,
  and commutator localization identities `chi_commBessel_tildeChiMul_eq` and
  `zeta_commBessel_tildeChiMul_eq`.
-/

set_option autoImplicit false

open Catlin
open scoped ContDiff ComplexConjugate ENNReal BigOperators Topology

namespace Catlin.C83.W9

/-! ## 1. Finite maximum helper, `d_{pq}`, `Λ₀`, and frame-coefficient constant `B` -/

section BasicAdmissibleQuantities

/-- Total symmetric maximum `max(b, max_{x ∈ s} f x)` over a `Finset`. -/
noncomputable def finsetFoldMax {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) : ℝ :=
  s.fold max b f

theorem le_finsetFoldMax_and_mem {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    b ≤ finsetFoldMax s b f ∧ ∀ x ∈ s, f x ≤ finsetFoldMax s b f := by
  classical
  unfold finsetFoldMax
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
      rw [Finset.fold_insert ha]
      refine ⟨ih.1.trans (le_max_right _ _), fun x hx => ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxs'
      · exact le_max_left _ _
      · exact (ih.2 x hxs').trans (le_max_right _ _)

theorem le_finsetFoldMax_init {α : Type*} (s : Finset α) (b : ℝ) (f : α → ℝ) :
    b ≤ finsetFoldMax s b f :=
  (le_finsetFoldMax_and_mem s b f).1

theorem le_finsetFoldMax {α : Type*} {s : Finset α} {x : α} (hx : x ∈ s) (b : ℝ) (f : α → ℝ) :
    f x ≤ finsetFoldMax s b f :=
  (le_finsetFoldMax_and_mem s b f).2 x hx

theorem finsetFoldMax_le {α : Type*} {s : Finset α} {b B : ℝ} {f : α → ℝ}
    (hb : b ≤ B) (hf : ∀ x ∈ s, f x ≤ B) :
    finsetFoldMax s b f ≤ B := by
  classical
  unfold finsetFoldMax
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | @insert a s' ha ih =>
      rw [Finset.fold_insert ha]
      exact max_le (hf a (Finset.mem_insert_self a s'))
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- Universal form-component dimension bound
`d_{pq} = \binom{n}{p} \max\{\binom{n}{q - 1}, \binom{n}{q}, \binom{n}{q + 1}\}` (guarded by
`1 ≤ q` on `q - 1`; `c83:aux:W9-admissible-const`). -/
def dpqW9 (n p q : ℕ) : ℕ :=
  n.choose p * max (if 1 ≤ q then n.choose (q - 1) else 0) (max (n.choose q) (n.choose (q + 1)))

theorem card_formIdx_eq (n p q : ℕ) :
    Fintype.card (FormIdx n p q) = n.choose p * n.choose q := by
  rw [Fintype.card_prod, card_multiIdx, card_multiIdx]

theorem card_formIdx_curr_le_dpqW9 (n p q : ℕ) :
    Fintype.card (FormIdx n p q) ≤ dpqW9 n p q := by
  rw [card_formIdx_eq, dpqW9]
  exact Nat.mul_le_mul_left _ ((le_max_left _ _).trans (le_max_right _ _))

theorem card_formIdx_succ_le_dpqW9 (n p q : ℕ) :
    Fintype.card (FormIdx n p (q + 1)) ≤ dpqW9 n p q := by
  rw [card_formIdx_eq, dpqW9]
  exact Nat.mul_le_mul_left _ ((le_max_right _ _).trans (le_max_right _ _))

theorem card_formIdx_pred_le_dpqW9 (n p q : ℕ) :
    Fintype.card (FormIdx n p (q - 1)) ≤ dpqW9 n p q := by
  by_cases hq : 1 ≤ q
  · rw [card_formIdx_eq, dpqW9]
    simp only [hq, ↓reduceIte]
    exact Nat.mul_le_mul_left _ (le_max_left _ _)
  · have hq0 : q = 0 := by omega
    subst hq0
    exact card_formIdx_curr_le_dpqW9 n p 0

/-- For `n ∈ {2, 3}` and `1 ≤ q ≤ n - 1`, `dpqW9 n p q` coincides with `n.choose p * n.choose q`. -/
theorem dpqW9_eq_choose_mul_of_le_three {n p q : ℕ} (hn2 : 2 ≤ n) (hn3 : n ≤ 3)
    (hq1 : 1 ≤ q) (hqn : q ≤ n - 1) :
    dpqW9 n p q = n.choose p * n.choose q := by
  have hcases : (n = 2 ∧ q = 1) ∨ (n = 3 ∧ q = 1) ∨ (n = 3 ∧ q = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (unfold dpqW9; congr 1)

theorem dpqW9_pos {n p q : ℕ} (hp : p ≤ n) (hq : q ≤ n) : 0 < dpqW9 n p q :=
  lt_of_lt_of_le (Nat.mul_pos (Nat.choose_pos hp) (Nat.choose_pos hq))
    (by rw [← card_formIdx_eq]; exact card_formIdx_curr_le_dpqW9 n p q)

theorem dpqW9_eq_zero_of_lt_left {n p q : ℕ} (hp : n < p) : dpqW9 n p q = 0 := by
  simp [dpqW9, Nat.choose_eq_zero_of_lt hp]

theorem dpqW9_eq_zero_of_lt_right {n p q : ℕ} (hq : n + 1 < q) : dpqW9 n p q = 0 := by
  have hq1 : 1 ≤ q := by omega
  have h1 : n < q - 1 := by omega
  have h2 : n < q := by omega
  have h3 : n < q + 1 := by omega
  simp [dpqW9, hq1, Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2,
    Nat.choose_eq_zero_of_lt h3]

/-- Entrywise Cauchy–Schwarz operator bound for an `I₁ × I₂` matrix `Ψ` with `|I₁|, |I₂| ≤ D` and
`‖Ψ a b‖ ≤ M₀` (`c83:aux:W9-mult-rho-uniform` Step 4). -/
theorem sum_norm_sq_mulVec_le_of_card_le {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    {D : ℕ} (hI₁ : Fintype.card I₁ ≤ D) (hI₂ : Fintype.card I₂ ≤ D)
    {M₀ : ℝ} (Ψ : Matrix I₁ I₂ ℂ) (hΨ : ∀ a b, ‖Ψ a b‖ ≤ M₀)
    (c : I₂ → ℂ) :
    (∑ a : I₁, ‖Ψ.mulVec c a‖ ^ 2) ≤ ((D : ℝ) * M₀) ^ 2 * ∑ b : I₂, ‖c b‖ ^ 2 := by
  have hrow : ∀ a : I₁, ‖Ψ.mulVec c a‖ ^ 2 ≤
      M₀ ^ 2 * (D : ℝ) * ∑ b : I₂, ‖c b‖ ^ 2 := by
    intro a
    have h1 : ‖Ψ.mulVec c a‖ ≤ M₀ * ∑ b : I₂, ‖c b‖ := by
      calc ‖Ψ.mulVec c a‖
          = ‖∑ b : I₂, Ψ a b * c b‖ := rfl
        _ ≤ ∑ b : I₂, ‖Ψ a b * c b‖ := norm_sum_le _ _
        _ = ∑ b : I₂, ‖Ψ a b‖ * ‖c b‖ := by simp
        _ ≤ ∑ b : I₂, M₀ * ‖c b‖ :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_right (hΨ a b) (norm_nonneg _)
        _ = M₀ * ∑ b : I₂, ‖c b‖ := by rw [← Finset.mul_sum]
    have hcs : (∑ b : I₂, ‖c b‖) ^ 2 ≤ (Fintype.card I₂ : ℝ) * ∑ b : I₂, ‖c b‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset I₂)
        (fun _ => (1 : ℝ)) (fun b => ‖c b‖)
    have hI₂_r : (Fintype.card I₂ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hI₂
    calc ‖Ψ.mulVec c a‖ ^ 2
        ≤ (M₀ * ∑ b : I₂, ‖c b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = M₀ ^ 2 * (∑ b : I₂, ‖c b‖) ^ 2 := by ring
      _ ≤ M₀ ^ 2 * ((Fintype.card I₂ : ℝ) * ∑ b : I₂, ‖c b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg M₀)
      _ ≤ M₀ ^ 2 * ((D : ℝ) * ∑ b : I₂, ‖c b‖ ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hI₂_r (Finset.sum_nonneg fun _ _ => sq_nonneg _))
            (sq_nonneg M₀)
      _ = M₀ ^ 2 * (D : ℝ) * ∑ b : I₂, ‖c b‖ ^ 2 := by ring
  have hI₁_r : (Fintype.card I₁ : ℝ) ≤ (D : ℝ) := by exact_mod_cast hI₁
  calc (∑ a : I₁, ‖Ψ.mulVec c a‖ ^ 2)
      ≤ ∑ _a : I₁, (M₀ ^ 2 * (D : ℝ) * ∑ b : I₂, ‖c b‖ ^ 2) :=
        Finset.sum_le_sum fun a _ => hrow a
    _ = (Fintype.card I₁ : ℝ) * (M₀ ^ 2 * (D : ℝ) * ∑ b : I₂, ‖c b‖ ^ 2) := by
        simp
    _ ≤ (D : ℝ) * (M₀ ^ 2 * (D : ℝ) * ∑ b : I₂, ‖c b‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hI₁_r
          (mul_nonneg (mul_nonneg (sq_nonneg M₀) (Nat.cast_nonneg D))
            (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = ((D : ℝ) * M₀) ^ 2 * ∑ b : I₂, ‖c b‖ ^ 2 := by ring

/-- Tangential cylinder scale factor `Λ₀ = max {1, L_Ψ R_S}` (`c83:aux:W9-admissible-const`). -/
noncomputable def constLambda0 (LPsi RS : ℝ) : ℝ :=
  max 1 (LPsi * RS)

theorem one_le_constLambda0 (LPsi RS : ℝ) : 1 ≤ constLambda0 LPsi RS :=
  le_max_left _ _

theorem mul_le_constLambda0 (LPsi RS : ℝ) : LPsi * RS ≤ constLambda0 LPsi RS :=
  le_max_right _ _

theorem constLambda0_pos (LPsi RS : ℝ) : 0 < constLambda0 LPsi RS :=
  zero_lt_one.trans_le (one_le_constLambda0 LPsi RS)

/-- Pointwise sum `∑_{j, i} |b_{ji}(y)|²` of squared pushforward frame coefficients in the standard
system (`c83:aux:W9-amp-base`). -/
noncomputable def bCoeffSumSq {n p q : ℕ} (st : standing n p q) (y : C87.ChartSpace n) : ℝ :=
  ∑ j : Fin n, ∑ i : Fin (2 * n), ‖st.stdSys.bCoeff j i y‖ ^ 2

/-- `B² = sup_{y ∈ Ψ(closedBall 0 (R₀ / 2))} ∑_{j, i} |b_{ji}(y)|²` (`c83:aux:W9-amp-base`,
`c83:aux:W9-admissible-const`). -/
noncomputable def constBFrameSq {n p q : ℕ} (st : standing n p q) : ℝ :=
  sSup (bCoeffSumSq st '' chartCompactBall st.stdSys st.R0)

/-- Admissible frame-coefficient bound `B = (constBFrameSq st)^{1/2} > 0` (`c83:aux:W9-amp-base`,
`c83:aux:W9-admissible-const`). -/
noncomputable def constBFrame {n p q : ℕ} (st : standing n p q) : ℝ :=
  Real.sqrt (constBFrameSq st)

theorem standing_isCompact_chartCompactBall {n p q : ℕ} (st : standing n p q) :
    IsCompact (chartCompactBall st.stdSys st.R0) := by
  refine (isCompact_closedBall (0 : Cn n) (st.R0 / 2)).image_of_continuousOn ?_
  exact st.stdSys.smooth_Ψ.continuousOn.mono st.closedBall_half_R0_sub_Uc

theorem chartCompactBall_subset_image_Uc {n p q : ℕ} (st : standing n p q) :
    chartCompactBall st.stdSys st.R0 ⊆ st.stdSys.Ψ '' st.stdSys.Uc :=
  Set.image_mono st.closedBall_half_R0_sub_Uc

theorem continuousOn_bCoeffSumSq {n p q : ℕ} (st : standing n p q) :
    ContinuousOn (bCoeffSumSq st) (chartCompactBall st.stdSys st.R0) := by
  refine continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun i _ => ?_
  exact (((st.stdSys.contDiffOn_bCoeff j i).continuousOn.mono
    (chartCompactBall_subset_image_Uc st)).norm).pow 2

theorem bddAbove_image_bCoeffSumSq {n p q : ℕ} (st : standing n p q) :
    BddAbove (bCoeffSumSq st '' chartCompactBall st.stdSys st.R0) :=
  ((standing_isCompact_chartCompactBall st).image_of_continuousOn
    (continuousOn_bCoeffSumSq st)).bddAbove

theorem bCoeffSumSq_le_constBFrameSq {n p q : ℕ} (st : standing n p q)
    {y : C87.ChartSpace n} (hy : y ∈ chartCompactBall st.stdSys st.R0) :
    bCoeffSumSq st y ≤ constBFrameSq st :=
  le_csSup (bddAbove_image_bCoeffSumSq st) ⟨y, hy, rfl⟩

theorem constBFrameSq_pos {n p q : ℕ} (st : standing n p q) :
    0 < constBFrameSq st := by
  let y₀ : C87.ChartSpace n := st.stdSys.Ψ 0
  have h0_cb : (0 : Cn n) ∈ Metric.closedBall (0 : Cn n) (st.R0 / 2) :=
    Metric.mem_closedBall_self (half_pos st.R0_pos).le
  have hy₀_K : y₀ ∈ chartCompactBall st.stdSys st.R0 :=
    ⟨0, h0_cb, rfl⟩
  have hy₀_Uc : y₀ ∈ st.stdSys.Ψ '' st.stdSys.Uc :=
    chartCompactBall_subset_image_Uc st hy₀_K
  have ha_pos : 0 < st.stdSys.aFn y₀ := st.stdSys.aFn_pos hy₀_Uc
  have hbn : st.stdSys.bCoeff st.S.normalIdx (C87.chartNormalIdx st.S.hn) y₀ =
      (st.stdSys.aFn y₀ : ℂ) :=
    st.stdSys.bCoeff_normal_eq_aFn hy₀_Uc
  have hterm : (st.stdSys.aFn y₀) ^ 2 ≤ bCoeffSumSq st y₀ := by
    have h1 : (st.stdSys.aFn y₀) ^ 2 =
        ‖st.stdSys.bCoeff st.S.normalIdx (C87.chartNormalIdx st.S.hn) y₀‖ ^ 2 := by
      rw [hbn, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
    rw [h1]
    have hinner :
        ‖st.stdSys.bCoeff st.S.normalIdx (C87.chartNormalIdx st.S.hn) y₀‖ ^ 2 ≤
          ∑ i : Fin (2 * n), ‖st.stdSys.bCoeff st.S.normalIdx i y₀‖ ^ 2 :=
      Finset.single_le_sum (f := fun i => ‖st.stdSys.bCoeff st.S.normalIdx i y₀‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
    exact hinner.trans
      (Finset.single_le_sum
        (f := fun j => ∑ i : Fin (2 * n), ‖st.stdSys.bCoeff j i y₀‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Finset.mem_univ st.S.normalIdx))
  exact (sq_pos_of_pos ha_pos).trans_le (hterm.trans (bCoeffSumSq_le_constBFrameSq st hy₀_K))

theorem constBFrame_pos {n p q : ℕ} (st : standing n p q) :
    0 < constBFrame st :=
  Real.sqrt_pos.mpr (constBFrameSq_pos st)

@[simp] theorem sq_constBFrame {n p q : ℕ} (st : standing n p q) :
    (constBFrame st) ^ 2 = constBFrameSq st :=
  Real.sq_sqrt (constBFrameSq_pos st).le

theorem bCoeffSumSq_le_sq_constBFrame {n p q : ℕ} (st : standing n p q)
    {y : C87.ChartSpace n} (hy : y ∈ chartCompactBall st.stdSys st.R0) :
    bCoeffSumSq st y ≤ (constBFrame st) ^ 2 := by
  rw [sq_constBFrame]
  exact bCoeffSumSq_le_constBFrameSq st hy

end BasicAdmissibleQuantities

/-! ## 2. Constant matrices `S₁, S₂` and `NormalAlgebraMatrixData` (`c83:aux:W9-normal-algebra`) -/

section NormalAlgebraMatrices

/-- Normal coordinate index `n - 1 : Fin n` (blueprint index `n`, equal to `S.normalIdx`). -/
def lastCoordIdx {n : ℕ} (hn : 1 ≤ n) : Fin n :=
  ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩

/-- Constant normal-symbol matrix `S₁` of `∂̄` on `(p,q)`-forms (`c83:aux:W9-normal-algebra` (1)):
`(S₁ u)_{I, L} = (-1)^{p+q} u_{I, L \ {n}}` if `n ∈ L`, and `0` otherwise (`0` when `n = 0`). -/
def normalMatrixS1 (n p q : ℕ) :
    Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
  open Classical in
  if hn : 1 ≤ n then
    fun a b =>
      if a.1 = b.1 ∧ lastCoordIdx hn ∈ a.2.1 ∧ a.2.1.erase (lastCoordIdx hn) = b.2.1 then
        (-1 : ℂ) ^ (p + q)
      else
        0
  else
    0

/-- Constant normal-symbol matrix `S₂` of `ϑ_g` on `(p,q)`-forms (`c83:aux:W9-normal-algebra` (1)):
`(S₂ u)_{I, K} = (-1)^{p+q} u_{I, K ∪ {n}}` if `n ∉ K` (`1 ≤ q`), and `0` otherwise. -/
def normalMatrixS2 (n p q : ℕ) :
    Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
  open Classical in
  if hn : 1 ≤ n then
    if _hq : 1 ≤ q then
      fun a b =>
        if a.1 = b.1 ∧ lastCoordIdx hn ∉ a.2.1 ∧
            Insert.insert (lastCoordIdx hn) a.2.1 = b.2.1 then
          (-1 : ℂ) ^ (p + q)
        else
          0
    else
      0
  else
    0

theorem mulVec_normalMatrixS1 {n p q : ℕ} (hn : 1 ≤ n)
    (c : FormIdx n p q → ℂ) (I : MultiIdx n p) (L : MultiIdx n (q + 1)) :
    (normalMatrixS1 n p q).mulVec c (I, L) =
      if hmem : lastCoordIdx hn ∈ L.1 then
        (-1 : ℂ) ^ (p + q) * c (I, MultiIdx.erase L (lastCoordIdx hn) hmem)
      else
        0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, normalMatrixS1, hn, ↓reduceDIte]
  by_cases hmem : lastCoordIdx hn ∈ L.1
  · simp only [hmem, ↓reduceDIte, true_and]
    let b₀ : FormIdx n p q := (I, MultiIdx.erase L (lastCoordIdx hn) hmem)
    rw [Finset.sum_eq_single b₀]
    · simp [b₀, MultiIdx.erase]
    · intro b _ hb_ne
      have hcond : ¬ (I = b.1 ∧ L.1.erase (lastCoordIdx hn) = b.2.1) := by
        rintro ⟨rfl, her⟩
        apply hb_ne
        ext : 1
        · rfl
        · exact Subtype.ext her.symm
      simp [hcond]
    · intro habs
      exact absurd (Finset.mem_univ b₀) habs
  · simp [hmem]

theorem mulVec_normalMatrixS2 {n p q : ℕ} (hn : 1 ≤ n) (hq : 1 ≤ q)
    (c : FormIdx n p q → ℂ) (I : MultiIdx n p) (K : MultiIdx n (q - 1)) :
    (normalMatrixS2 n p q).mulVec c (I, K) =
      if hmem : lastCoordIdx hn ∈ K.1 then
        0
      else
        (-1 : ℂ) ^ (p + q) *
          c (I, ⟨Insert.insert (lastCoordIdx hn) K.1, by
            rw [Finset.card_insert_of_notMem hmem, K.2, Nat.sub_add_cancel hq]⟩) := by
  classical
  simp only [Matrix.mulVec, dotProduct, normalMatrixS2, hn, hq, ↓reduceDIte]
  by_cases hmem : lastCoordIdx hn ∈ K.1
  · simp [hmem]
  · simp only [hmem, ↓reduceDIte, not_false_eq_true, true_and]
    let b₀ : FormIdx n p q :=
      (I, ⟨Insert.insert (lastCoordIdx hn) K.1, by
        rw [Finset.card_insert_of_notMem hmem, K.2, Nat.sub_add_cancel hq]⟩)
    rw [Finset.sum_eq_single b₀]
    · simp [b₀]
    · intro b _ hb_ne
      have hcond : ¬ (I = b.1 ∧ Insert.insert (lastCoordIdx hn) K.1 = b.2.1) := by
        rintro ⟨rfl, hins⟩
        apply hb_ne
        ext : 1
        · rfl
        · exact Subtype.ext hins.symm
      simp [hcond]
    · intro habs
      exact absurd (Finset.mem_univ b₀) habs

/-- `S₂ c` vanishes whenever all normal components (`n ∈ J`) of `c` vanish
(`c83:aux:W9-normal-algebra` (1), `c83:aux:W9-amp-pairing` Step 6). -/
theorem mulVec_normalMatrixS2_eq_zero_of_normal_zero {n p q : ℕ} (hn : 1 ≤ n)
    {c : FormIdx n p q → ℂ}
    (hnorm : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      lastCoordIdx hn ∈ J.1 → c (I, J) = 0) :
    (normalMatrixS2 n p q).mulVec c = 0 := by
  classical
  funext ⟨I, K⟩
  change (normalMatrixS2 n p q).mulVec c (I, K) = 0
  by_cases hq : 1 ≤ q
  · rw [mulVec_normalMatrixS2 hn hq]
    split_ifs with hmem
    · rfl
    · let J₀ : MultiIdx n q :=
        ⟨Insert.insert (lastCoordIdx hn) K.1, by
          rw [Finset.card_insert_of_notMem hmem, K.2, Nat.sub_add_cancel hq]⟩
      have hJ₀ : lastCoordIdx hn ∈ J₀.1 := Finset.mem_insert_self _ _
      change (-1 : ℂ) ^ (p + q) * c (I, J₀) = 0
      rw [hnorm I J₀ hJ₀, mul_zero]
  · simp [Matrix.mulVec, dotProduct, normalMatrixS2, hn, hq]

/-- `S₁` is an `ℓ²` contraction on component vectors (`c83:aux:W9-amp-commutators` Step 6:
"`S₁` maps components to `±` components injectively"). -/
theorem sum_norm_sq_mulVec_normalMatrixS1_le {n p q : ℕ} (c : FormIdx n p q → ℂ) :
    (∑ a : FormIdx n p (q + 1), ‖(normalMatrixS1 n p q).mulVec c a‖ ^ 2) ≤
      ∑ b : FormIdx n p q, ‖c b‖ ^ 2 := by
  classical
  by_cases hn : 1 ≤ n
  · let s : Finset (FormIdx n p (q + 1)) := Finset.univ.filter fun a => lastCoordIdx hn ∈ a.2.1
    have hsum_eq :
        (∑ a : FormIdx n p (q + 1), ‖(normalMatrixS1 n p q).mulVec c a‖ ^ 2) =
          ∑ a ∈ s, ‖(normalMatrixS1 n p q).mulVec c a‖ ^ 2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s) fun a _ ha => ?_
      rcases a with ⟨I, L⟩
      have hnot : lastCoordIdx hn ∉ L.1 := by simpa [s] using ha
      rw [mulVec_normalMatrixS1 hn]
      simp [hnot]
    rw [hsum_eq, ← Finset.sum_attach s]
    let emb : {x // x ∈ s} → FormIdx n p q := fun a =>
      have hmem : lastCoordIdx hn ∈ a.1.2.1 := (Finset.mem_filter.mp a.2).2
      (a.1.1, MultiIdx.erase a.1.2 (lastCoordIdx hn) hmem)
    have heval : ∀ a ∈ s.attach,
        ‖(normalMatrixS1 n p q).mulVec c a.1‖ ^ 2 = ‖c (emb a)‖ ^ 2 := by
      rintro ⟨⟨I, L⟩, ha⟩ _
      have hmem : lastCoordIdx hn ∈ L.1 := (Finset.mem_filter.mp ha).2
      rw [mulVec_normalMatrixS1 hn]
      simp [hmem, emb]
    rw [Finset.sum_congr rfl heval]
    let t : Finset (FormIdx n p q) := s.attach.image emb
    have hinj : Set.InjOn emb ↑s.attach := by
      rintro ⟨⟨I₁, L₁⟩, h₁⟩ _ ⟨⟨I₂, L₂⟩, h₂⟩ _ heq
      have hmem₁ : lastCoordIdx hn ∈ L₁.1 := (Finset.mem_filter.mp h₁).2
      have hmem₂ : lastCoordIdx hn ∈ L₂.1 := (Finset.mem_filter.mp h₂).2
      have hI : I₁ = I₂ := congrArg Prod.fst heq
      have hJ : L₁.1.erase (lastCoordIdx hn) = L₂.1.erase (lastCoordIdx hn) :=
        congrArg (fun x : FormIdx n p q => x.2.1) heq
      have hL : L₁.1 = L₂.1 := by
        have hins := congrArg (Insert.insert (lastCoordIdx hn)) hJ
        rwa [Finset.insert_erase hmem₁, Finset.insert_erase hmem₂] at hins
      subst hI
      exact Subtype.ext (Prod.ext rfl (Subtype.ext hL))
    calc (∑ a ∈ s.attach, ‖c (emb a)‖ ^ 2)
      _ = ∑ b ∈ t, ‖c b‖ ^ 2 := by
          dsimp [t]
          rw [Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy]
      _ ≤ ∑ b : FormIdx n p q, ‖c b‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  · have h0 : ∀ a : FormIdx n p (q + 1), (normalMatrixS1 n p q).mulVec c a = 0 := fun a => by
      simp [Matrix.mulVec, dotProduct, normalMatrixS1, hn]
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `S₂` is an `ℓ²` contraction on component vectors (`c83:aux:W9-amp-pairing` Step 11:
"`S₂` maps components to `±` components injectively"). -/
theorem sum_norm_sq_mulVec_normalMatrixS2_le {n p q : ℕ} (c : FormIdx n p q → ℂ) :
    (∑ a : FormIdx n p (q - 1), ‖(normalMatrixS2 n p q).mulVec c a‖ ^ 2) ≤
      ∑ b : FormIdx n p q, ‖c b‖ ^ 2 := by
  classical
  by_cases hn : 1 ≤ n
  · by_cases hq : 1 ≤ q
    · let s : Finset (FormIdx n p (q - 1)) := Finset.univ.filter fun a => lastCoordIdx hn ∉ a.2.1
      have hsum_eq :
          (∑ a : FormIdx n p (q - 1), ‖(normalMatrixS2 n p q).mulVec c a‖ ^ 2) =
            ∑ a ∈ s, ‖(normalMatrixS2 n p q).mulVec c a‖ ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.subset_univ s) fun a _ ha => ?_
        rcases a with ⟨I, K⟩
        have hmem : lastCoordIdx hn ∈ K.1 := by simpa [s] using ha
        rw [mulVec_normalMatrixS2 hn hq]
        simp [hmem]
      rw [hsum_eq, ← Finset.sum_attach s]
      let emb : {x // x ∈ s} → FormIdx n p q := fun a =>
        have hnot : lastCoordIdx hn ∉ a.1.2.1 := (Finset.mem_filter.mp a.2).2
        (a.1.1, ⟨Insert.insert (lastCoordIdx hn) a.1.2.1, by
          rw [Finset.card_insert_of_notMem hnot, a.1.2.2, Nat.sub_add_cancel hq]⟩)
      have heval : ∀ a ∈ s.attach,
          ‖(normalMatrixS2 n p q).mulVec c a.1‖ ^ 2 = ‖c (emb a)‖ ^ 2 := by
        rintro ⟨⟨I, K⟩, ha⟩ _
        have hnot : lastCoordIdx hn ∉ K.1 := (Finset.mem_filter.mp ha).2
        rw [mulVec_normalMatrixS2 hn hq]
        simp [hnot, emb]
      rw [Finset.sum_congr rfl heval]
      let t : Finset (FormIdx n p q) := s.attach.image emb
      have hinj : Set.InjOn emb ↑s.attach := by
        rintro ⟨⟨I₁, K₁⟩, h₁⟩ _ ⟨⟨I₂, K₂⟩, h₂⟩ _ heq
        have hnot₁ : lastCoordIdx hn ∉ K₁.1 := (Finset.mem_filter.mp h₁).2
        have hnot₂ : lastCoordIdx hn ∉ K₂.1 := (Finset.mem_filter.mp h₂).2
        have hI : I₁ = I₂ := congrArg Prod.fst heq
        have hJ : Insert.insert (lastCoordIdx hn) K₁.1 = Insert.insert (lastCoordIdx hn) K₂.1 :=
          congrArg (fun x : FormIdx n p q => x.2.1) heq
        have hK : K₁.1 = K₂.1 := by
          have her := congrArg (fun u : Finset (Fin n) => u.erase (lastCoordIdx hn)) hJ
          rwa [Finset.erase_insert hnot₁, Finset.erase_insert hnot₂] at her
        subst hI
        exact Subtype.ext (Prod.ext rfl (Subtype.ext hK))
      calc (∑ a ∈ s.attach, ‖c (emb a)‖ ^ 2)
        _ = ∑ b ∈ t, ‖c b‖ ^ 2 := by
            dsimp [t]
            rw [Finset.sum_image fun x hx y hy hxy => hinj hx hy hxy]
        _ ≤ ∑ b : FormIdx n p q, ‖c b‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    · have h0 : ∀ a : FormIdx n p (q - 1), (normalMatrixS2 n p q).mulVec c a = 0 := fun a => by
        simp [Matrix.mulVec, dotProduct, normalMatrixS2, hn, hq]
      simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · have h0 : ∀ a : FormIdx n p (q - 1), (normalMatrixS2 n p q).mulVec c a = 0 := fun a => by
      simp [Matrix.mulVec, dotProduct, normalMatrixS2, hn]
    simp only [h0, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Finset.sum_const_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Entrywise tangential partial derivative `∂_{x'_i} M` of a matrix-valued chart function
(`c83:aux:W9-amp-constants` (3)). -/
noncomputable def partialTangentialMatrix {d : ℕ} {I₁ I₂ : Type*} (i : Fin d)
    (M : C87.TangentialSpace d × ℝ → Matrix I₁ I₂ ℂ) :
    C87.TangentialSpace d × ℝ → Matrix I₁ I₂ ℂ :=
  fun y a b => C87.partialTangential i (fun w => M w a b) y

/-- Entrywise normal partial derivative `∂_t M` of a matrix-valued chart function. -/
noncomputable def partialNormalMatrix {d : ℕ} {I₁ I₂ : Type*}
    (M : C87.TangentialSpace d × ℝ → Matrix I₁ I₂ ℂ) :
    C87.TangentialSpace d × ℝ → Matrix I₁ I₂ ℂ :=
  fun y a b => C87.partialNormal (fun w => M w a b) y

/-- Smooth matrix-valued coefficient families of Lemma 19.16 (`c83:aux:W9-normal-algebra`) for
bidegrees `(p, q)` and `(p, q - 1)`, referenced in Conventions 21.7, 21.9, and 21.13. -/
structure NormalAlgebraMatrixData (n p q : ℕ) where
  /-- Tangential `∂̄` coefficient matrices `D^{(1)}_i` (`1 ≤ i < 2n`, indexed by `Fin (2 * n - 1)`). -/
  D1 : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ
  /-- Zeroth-order `∂̄` coefficient matrix `D^{(1)}_0`. -/
  D1_0 : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ
  /-- Tangential `ϑ_g` coefficient matrices `D^{(2)}_i` (`1 ≤ i < 2n`). -/
  D2 : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ
  /-- Zeroth-order `ϑ_g` coefficient matrix `D^{(2)}_0`. -/
  D2_0 : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ
  /-- Tangential normal-derivative matrices `A_i` (`1 ≤ i < 2n`) on `(p,q)`-forms. -/
  A : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p q) (FormIdx n p q) ℂ
  /-- Zeroth-order normal-derivative matrix `A_0` on `(p,q)`-forms. -/
  A0 : C87.ChartSpace n → Matrix (FormIdx n p q) (FormIdx n p q) ℂ
  /-- `∂̄` normal-derivative matrix `B_1` on `(p,q)`-forms. -/
  B1 : C87.ChartSpace n → Matrix (FormIdx n p q) (FormIdx n p (q + 1)) ℂ
  /-- `ϑ_g` normal-derivative matrix `B_2` on `(p,q)`-forms. -/
  B2 : C87.ChartSpace n → Matrix (FormIdx n p q) (FormIdx n p (q - 1)) ℂ
  /-- Tangential normal-derivative matrices `A^♭_i` (`1 ≤ i < 2n`) on `(p, q - 1)`-forms
  (`\eqref{c83:eq:W9-normal-W}`). -/
  AFlat : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ
  /-- Zeroth-order normal-derivative matrix `A^♭_0` on `(p, q - 1)`-forms. -/
  AFlat0 : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p (q - 1)) ℂ

/-- Zero normal-algebra matrix bundle (for unconditional default constructors and sanity checks). -/
def NormalAlgebraMatrixData.zero (n p q : ℕ) : NormalAlgebraMatrixData n p q where
  D1 := 0
  D1_0 := 0
  D2 := 0
  D2_0 := 0
  A := 0
  A0 := 0
  B1 := 0
  B2 := 0
  AFlat := 0
  AFlat0 := 0

/-- Entrywise `C^∞` smoothness of all 10 matrix families of `NormalAlgebraMatrixData` on `U`. -/
def NormalAlgebraMatrixData.SmoothOn {n p q : ℕ} (ops : NormalAlgebraMatrixData n p q)
    (U : Set (C87.ChartSpace n)) : Prop :=
  (∀ i a b, ContDiffOn ℝ ∞ (fun y => ops.D1 i y a b) U) ∧
  (∀ a b, ContDiffOn ℝ ∞ (fun y => ops.D1_0 y a b) U) ∧
  (∀ i a b, ContDiffOn ℝ ∞ (fun y => ops.D2 i y a b) U) ∧
  (∀ a b, ContDiffOn ℝ ∞ (fun y => ops.D2_0 y a b) U) ∧
  (∀ i a b, ContDiffOn ℝ ∞ (fun y => ops.A i y a b) U) ∧
  (∀ a b, ContDiffOn ℝ ∞ (fun y => ops.A0 y a b) U) ∧
  (∀ a b, ContDiffOn ℝ ∞ (fun y => ops.B1 y a b) U) ∧
  (∀ a b, ContDiffOn ℝ ∞ (fun y => ops.B2 y a b) U) ∧
  (∀ i a b, ContDiffOn ℝ ∞ (fun y => ops.AFlat i y a b) U) ∧
  (∀ a b, ContDiffOn ℝ ∞ (fun y => ops.AFlat0 y a b) U)

theorem NormalAlgebraMatrixData.smoothOn_zero (n p q : ℕ) (U : Set (C87.ChartSpace n)) :
    (NormalAlgebraMatrixData.zero n p q).SmoothOn U :=
  ⟨fun _ _ _ => contDiffOn_const, fun _ _ => contDiffOn_const,
    fun _ _ _ => contDiffOn_const, fun _ _ => contDiffOn_const,
    fun _ _ _ => contDiffOn_const, fun _ _ => contDiffOn_const,
    fun _ _ => contDiffOn_const, fun _ _ => contDiffOn_const,
    fun _ _ _ => contDiffOn_const, fun _ _ => contDiffOn_const⟩

end NormalAlgebraMatrices

/-! ## 3. Fourier multiplier & commutator seminorms `β_m`, `γ_{s,m}` and `[Λ^s, b]` -/

section MultiplierAndCommutatorSeminorms

variable {n : ℕ}

/-- Extended-real multiplier seminorm
`β_r^{ENN}(b) = ⨆_{t ∈ ℝ} ∫_{ℝ^{2n-1}} (1 + |η|²)^{|r| / 2} |b̂(η, t)| d̄η ∈ [0, ∞]`
(`c83:aux:W9-mult-fixed`). -/
noncomputable def multBetaENN (r : ℝ) (b : C87.ChartSpace n → ℂ) : ENNReal :=
  ⨆ t : ℝ,
    ∫⁻ η : C87.TangentialSpace (2 * n - 1),
      ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|r| / 2 : ℝ) * ‖partialFourier b (η, t)‖)
        ∂(dbarMeasure (2 * n - 1))

/-- Real multiplier seminorm `β_r(b) = (multBetaENN r b).toReal ≥ 0` (`c83:aux:W9-mult-fixed`). -/
noncomputable def multBeta (r : ℝ) (b : C87.ChartSpace n → ℂ) : ℝ :=
  (multBetaENN r b).toReal

/-- Entrywise maximum multiplier seminorm `max_{a, b} β_r(B_{ab})` for matrix-valued `B`
(`c83:aux:W9-mult-fixed`, `c83:aux:W9-admissible-const`). -/
noncomputable def multBetaMatrix {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (r : ℝ) (B : C87.ChartSpace n → Matrix I₁ I₂ ℂ) : ℝ :=
  finsetFoldMax (Finset.univ : Finset (I₁ × I₂)) 0
    (fun ab => multBeta r (fun y => B y ab.1 ab.2))

/-- Extended-real commutator seminorm
`γ_{s,r}^{ENN}(b) = ⨆_{t ∈ ℝ} ∫_{ℝ^{2n-1}} |η| (1 + |η|²)^{(|s-1| + |r|) / 2} |b̂(η, t)| d̄η ∈ [0, ∞]`
(`c83:aux:W9-commutator`). -/
noncomputable def commGammaENN (s r : ℝ) (b : C87.ChartSpace n → ℂ) : ENNReal :=
  ⨆ t : ℝ,
    ∫⁻ η : C87.TangentialSpace (2 * n - 1),
      ENNReal.ofReal
        (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |r|) / 2 : ℝ) * ‖partialFourier b (η, t)‖)
        ∂(dbarMeasure (2 * n - 1))

/-- Real commutator seminorm `γ_{s,r}(b) = (commGammaENN s r b).toReal ≥ 0`
(`c83:aux:W9-commutator`). -/
noncomputable def commGamma (s r : ℝ) (b : C87.ChartSpace n → ℂ) : ℝ :=
  (commGammaENN s r b).toReal

/-- Entrywise maximum commutator seminorm `max_{a, b} γ_{s,r}(B_{ab})` for matrix-valued `B`
(`c83:aux:W9-commutator`, `c83:aux:W9-admissible-const`). -/
noncomputable def commGammaMatrix {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (s r : ℝ) (B : C87.ChartSpace n → Matrix I₁ I₂ ℂ) : ℝ :=
  finsetFoldMax (Finset.univ : Finset (I₁ × I₂)) 0
    (fun ab => commGamma s r (fun y => B y ab.1 ab.2))

/-- Scalar tangential Bessel commutator `([Λ^s, b] h)(y) = Λ^s(b h)(y) - b(y) (Λ^s h)(y)`
(`c83:aux:W9-commutator`, `c83:aux:W9-admissible-const`). -/
noncomputable def commBessel (s : ℝ) (b h : C87.ChartSpace n → ℂ) : C87.ChartSpace n → ℂ :=
  fun y => tangentialBessel s (fun w => b w * h w) y - b y * tangentialBessel s h y

/-- Matrix-vector tangential Bessel commutator `([Λ^s, B] f)_a = ∑_b [Λ^s, B_{ab}] f_b`
(`c83:aux:W9-amp-commutators` Step 5, `c83:aux:W9-amp-pairing` Step 6). -/
noncomputable def commBesselMatrix {I₁ I₂ : Type*} [Fintype I₂] (s : ℝ)
    (B : C87.ChartSpace n → Matrix I₁ I₂ ℂ) (f : I₂ → C87.ChartSpace n → ℂ) :
    I₁ → C87.ChartSpace n → ℂ :=
  fun a y => ∑ b : I₂, commBessel s (fun w => B w a b) (f b) y

theorem multBeta_nonneg (r : ℝ) (b : C87.ChartSpace n → ℂ) : 0 ≤ multBeta r b :=
  ENNReal.toReal_nonneg

theorem multBetaMatrix_nonneg {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (r : ℝ) (B : C87.ChartSpace n → Matrix I₁ I₂ ℂ) : 0 ≤ multBetaMatrix r B :=
  le_finsetFoldMax_init _ _ _

theorem le_multBetaMatrix {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (r : ℝ) (B : C87.ChartSpace n → Matrix I₁ I₂ ℂ) (a : I₁) (b : I₂) :
    multBeta r (fun y => B y a b) ≤ multBetaMatrix r B := by
  unfold multBetaMatrix
  exact le_finsetFoldMax (Finset.mem_univ (a, b)) 0
    (fun ab : I₁ × I₂ => multBeta r (fun y => B y ab.1 ab.2))

theorem commGamma_nonneg (s r : ℝ) (b : C87.ChartSpace n → ℂ) : 0 ≤ commGamma s r b :=
  ENNReal.toReal_nonneg

theorem commGammaMatrix_nonneg {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (s r : ℝ) (B : C87.ChartSpace n → Matrix I₁ I₂ ℂ) : 0 ≤ commGammaMatrix s r B :=
  le_finsetFoldMax_init _ _ _

theorem le_commGammaMatrix {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (s r : ℝ) (B : C87.ChartSpace n → Matrix I₁ I₂ ℂ) (a : I₁) (b : I₂) :
    commGamma s r (fun y => B y a b) ≤ commGammaMatrix s r B := by
  unfold commGammaMatrix
  exact le_finsetFoldMax (Finset.mem_univ (a, b)) 0
    (fun ab : I₁ × I₂ => commGamma s r (fun y => B y ab.1 ab.2))

/-- Monotonicity of `multBetaENN r b` in `|r|` (`c83:aux:W9-amp-consequences` Step 7). -/
theorem multBetaENN_mono_abs {r₁ r₂ : ℝ} (hr : |r₁| ≤ |r₂|) (b : C87.ChartSpace n → ℂ) :
    multBetaENN r₁ b ≤ multBetaENN r₂ b := by
  refine iSup_mono fun t => MeasureTheory.lintegral_mono fun η => ENNReal.ofReal_le_ofReal ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖η‖]) (by linarith)

theorem multBeta_mono_abs {r₁ r₂ : ℝ} (hr : |r₁| ≤ |r₂|) {b : C87.ChartSpace n → ℂ}
    (hfin : multBetaENN r₂ b ≠ ⊤) :
    multBeta r₁ b ≤ multBeta r₂ b :=
  ENNReal.toReal_mono hfin (multBetaENN_mono_abs hr b)

private theorem partialFourier_zero_ae (t : ℝ) :
    (fun η : C87.TangentialSpace (2 * n - 1) =>
      partialFourier (0 : C87.ChartSpace n → ℂ) (η, t)) =ᵐ[MeasureTheory.volume] 0 := by
  classical
  have hg : MeasureTheory.MemLp (0 : C87.TangentialSpace (2 * n - 1) → ℂ)
      2 MeasureTheory.volume := MeasureTheory.MemLp.zero
  have hlp : hg.toLp (0 : C87.TangentialSpace (2 * n - 1) → ℂ) = 0 :=
    MeasureTheory.MemLp.toLp_zero hg
  have hae : ((C87.fourier (2 * n - 1))
      (hg.toLp (0 : C87.TangentialSpace (2 * n - 1) → ℂ)) : _ → ℂ)
      =ᵐ[MeasureTheory.volume] 0 := by
    rw [hlp, map_zero]
    exact MeasureTheory.Lp.coeFn_zero _ _ _
  filter_upwards [hae] with η hη
  have hslice : (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (0 : C87.ChartSpace n → ℂ) (x', t)) = 0 := rfl
  simp only [partialFourier, hslice, hg, ↓reduceDIte, fourierHatL2]
  have hη0 : ((C87.fourier (2 * n - 1))
      (hg.toLp (0 : C87.TangentialSpace (2 * n - 1) → ℂ)) : _ → ℂ) η = 0 := hη
  rw [hη0, mul_zero]
  rfl

@[simp] theorem multBetaENN_zero (r : ℝ) :
    multBetaENN r (0 : C87.ChartSpace n → ℂ) = 0 := by
  have hterm : ∀ t : ℝ,
      ∫⁻ η : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|r| / 2 : ℝ) *
          ‖partialFourier (0 : C87.ChartSpace n → ℂ) (η, t)‖) ∂(dbarMeasure (2 * n - 1)) = 0 := by
    intro t
    rw [dbarMeasure, MeasureTheory.lintegral_smul_measure]
    have hae :
        (fun η : C87.TangentialSpace (2 * n - 1) =>
          ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (|r| / 2 : ℝ) *
            ‖partialFourier (0 : C87.ChartSpace n → ℂ) (η, t)‖))
        =ᵐ[MeasureTheory.volume] 0 := by
      filter_upwards [partialFourier_zero_ae (n := n) t] with η hη
      have h0 : partialFourier (0 : C87.ChartSpace n → ℂ) (η, t) = 0 := hη
      simp [h0]
    rw [MeasureTheory.lintegral_congr_ae hae]
    simp
  simp [multBetaENN, hterm]

@[simp] theorem multBeta_zero (r : ℝ) :
    multBeta r (0 : C87.ChartSpace n → ℂ) = 0 := by
  simp [multBeta]

@[simp] theorem commGammaENN_zero (s r : ℝ) :
    commGammaENN s r (0 : C87.ChartSpace n → ℂ) = 0 := by
  have hterm : ∀ t : ℝ,
      ∫⁻ η : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |r|) / 2 : ℝ) *
          ‖partialFourier (0 : C87.ChartSpace n → ℂ) (η, t)‖) ∂(dbarMeasure (2 * n - 1)) = 0 := by
    intro t
    rw [dbarMeasure, MeasureTheory.lintegral_smul_measure]
    have hae :
        (fun η : C87.TangentialSpace (2 * n - 1) =>
          ENNReal.ofReal (‖η‖ * (1 + ‖η‖ ^ 2) ^ ((|s - 1| + |r|) / 2 : ℝ) *
            ‖partialFourier (0 : C87.ChartSpace n → ℂ) (η, t)‖))
        =ᵐ[MeasureTheory.volume] 0 := by
      filter_upwards [partialFourier_zero_ae (n := n) t] with η hη
      have h0 : partialFourier (0 : C87.ChartSpace n → ℂ) (η, t) = 0 := hη
      simp [h0]
    rw [MeasureTheory.lintegral_congr_ae hae]
    simp
  simp [commGammaENN, hterm]

@[simp] theorem commGamma_zero (s r : ℝ) :
    commGamma s r (0 : C87.ChartSpace n → ℂ) = 0 := by
  simp [commGamma]

/-! ### Cutoff extension `χ̃ b` by `0` -/

/-- Extension by `0` of a scalar chart function `b` via multiplication by `χ̃`
(`c83:aux:W9-admissible-const`). -/
def tildeChiMul (tildeChi : C87.ChartSpace n → ℝ) (b : C87.ChartSpace n → ℂ) :
    C87.ChartSpace n → ℂ :=
  fun y => (tildeChi y : ℂ) * b y

/-- Extension by `0` of a matrix-valued chart function `B` via multiplication by `χ̃`
(`c83:aux:W9-admissible-const`). -/
def tildeChiMulMatrix {I₁ I₂ : Type*} (tildeChi : C87.ChartSpace n → ℝ)
    (B : C87.ChartSpace n → Matrix I₁ I₂ ℂ) :
    C87.ChartSpace n → Matrix I₁ I₂ ℂ :=
  fun y a b => (tildeChi y : ℂ) * B y a b

theorem tsupport_tildeChiMul_subset (tildeChi : C87.ChartSpace n → ℝ)
    (b : C87.ChartSpace n → ℂ) :
    tsupport (tildeChiMul tildeChi b) ⊆ tsupport tildeChi := by
  refine closure_mono ?_
  intro y hy
  rw [Function.mem_support] at hy ⊢
  intro h0
  apply hy
  simp [tildeChiMul, h0]

theorem hasCompactSupport_tildeChiMul {tildeChi : C87.ChartSpace n → ℝ}
    (hcs : HasCompactSupport tildeChi) (b : C87.ChartSpace n → ℂ) :
    HasCompactSupport (tildeChiMul tildeChi b) :=
  HasCompactSupport.of_support_subset_isCompact hcs
    ((subset_tsupport _).trans (tsupport_tildeChiMul_subset tildeChi b))

/-- If `χ̃ ∈ C_c^∞(ℝ^{2n})` has `tsupport χ̃ ⊆ U` (`U` open) and `b` is `C^∞` on `U`, then `χ̃ b`
is globally `C^∞` on `ℝ^{2n}` (`c83:aux:W9-admissible-const`). -/
theorem contDiff_tildeChiMul {tildeChi : C87.ChartSpace n → ℝ} {U : Set (C87.ChartSpace n)}
    {b : C87.ChartSpace n → ℂ}
    (hχ : ContDiff ℝ ∞ tildeChi) (hU : IsOpen U) (hsupp : tsupport tildeChi ⊆ U)
    (hb : ContDiffOn ℝ ∞ b U) :
    ContDiff ℝ ∞ (tildeChiMul tildeChi b) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ U
  · have hχc : ContDiffOn ℝ ∞ (fun w => (tildeChi w : ℂ)) U :=
      (Complex.ofRealCLM.contDiff.comp hχ).contDiffOn
    exact (hχc.mul hb).contDiffAt (hU.mem_nhds hy)
  · have hnot : y ∉ tsupport tildeChi := fun h => hy (hsupp h)
    have hopen : IsOpen (tsupport tildeChi)ᶜ := (isClosed_tsupport tildeChi).isOpen_compl
    have hev : tildeChiMul tildeChi b =ᶠ[nhds y] (fun _ => (0 : ℂ)) := by
      filter_upwards [hopen.mem_nhds hnot] with w hw
      have hw0 : tildeChi w = 0 := image_eq_zero_of_notMem_tsupport hw
      simp [tildeChiMul, hw0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end MultiplierAndCommutatorSeminorms

/-! ## 4. Constructive existence of fixed cutoffs `(θ, χ, χ̃)` and primary node `admissibleConstants` -/

section AdmissibleConstantsBundle

theorem isOpen_stdSys_image_of_subset {n p q : ℕ} (st : standing n p q)
    {O : Set (Cn n)} (hO : IsOpen O) (hsub : O ⊆ st.stdSys.Uc) :
    IsOpen (st.stdSys.Ψ '' O) := by
  have heq : st.stdSys.Ψ '' O = st.stdSys.Ψ '' st.stdSys.Uc ∩ st.stdSys.Ψinv ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hsub hz, rfl⟩, ?_⟩
      change st.stdSys.Ψinv (st.stdSys.Ψ z) ∈ O
      rwa [st.stdSys.left_inv z (hsub hz)]
    · rintro ⟨⟨z, hz, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change st.stdSys.Ψinv (st.stdSys.Ψ z) ∈ O at hy
      rwa [st.stdSys.left_inv z hz] at hy
  rw [heq]
  exact st.stdSys.smooth_Ψinv.continuousOn.isOpen_inter_preimage st.stdSys.isOpen_image hO

theorem ball_two_R1_subset_Uc {n p q : ℕ} (st : standing n p q) :
    Metric.ball (0 : Cn n) (2 * st.R1) ⊆ st.stdSys.Uc :=
  Metric.ball_subset_closedBall.trans
    ((st.closedBall_two_R1_sub.trans Set.inter_subset_right).trans
      (Metric.ball_subset_closedBall.trans st.closedBall_half_R0_sub_Uc))

/-- Axiom-free existence of the nested smooth cutoffs `(θ, χ, χ̃)` of Convention 21.7
(`c83:aux:W9-admissible-const`) from `C87.exists_contDiff_cutoff_of_isCompact`. -/
theorem exists_fixedCutoffs {n p q : ℕ} (st : standing n p q) :
    ∃ (theta chi tildeChi : C87.ChartSpace n → ℝ),
      ContDiff ℝ ∞ theta ∧ ContDiff ℝ ∞ chi ∧ ContDiff ℝ ∞ tildeChi ∧
      HasCompactSupport theta ∧ HasCompactSupport chi ∧ HasCompactSupport tildeChi ∧
      (∀ y, 0 ≤ theta y) ∧ (∀ y, theta y ≤ 1) ∧
      (∀ y, 0 ≤ chi y) ∧ (∀ y, chi y ≤ 1) ∧
      (∀ y, 0 ≤ tildeChi y) ∧ (∀ y, tildeChi y ≤ 1) ∧
      (∀ y ∈ st.stdSys.Ψ '' Metric.closedBall (0 : Cn n) (st.R1 / 2), theta y = 1) ∧
      (∀ y ∈ tsupport theta, chi y = 1) ∧
      (∀ y ∈ tsupport chi, tildeChi y = 1) ∧
      tsupport tildeChi ⊆ st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * st.R1) := by
  have hR1 : 0 < st.R1 := st.R1_pos
  have hsub2 : Metric.ball (0 : Cn n) (2 * st.R1) ⊆ st.stdSys.Uc := ball_two_R1_subset_Uc st
  have hsub32 : Metric.ball (0 : Cn n) (3 * st.R1 / 2) ⊆ st.stdSys.Uc :=
    (Metric.ball_subset_ball (by linarith)).trans hsub2
  have hsub1 : Metric.ball (0 : Cn n) st.R1 ⊆ st.stdSys.Uc :=
    (Metric.ball_subset_ball (by linarith)).trans hsub32
  have hsub12 : Metric.closedBall (0 : Cn n) (st.R1 / 2) ⊆ Metric.ball (0 : Cn n) st.R1 :=
    Metric.closedBall_subset_ball (by linarith)
  have hK0 : IsCompact (st.stdSys.Ψ '' Metric.closedBall (0 : Cn n) (st.R1 / 2)) :=
    (isCompact_closedBall (0 : Cn n) (st.R1 / 2)).image_of_continuousOn
      (st.stdSys.smooth_Ψ.continuousOn.mono (hsub12.trans hsub1))
  have hU0 : IsOpen (st.stdSys.Ψ '' Metric.ball (0 : Cn n) st.R1) :=
    isOpen_stdSys_image_of_subset st Metric.isOpen_ball hsub1
  have hU1 : IsOpen (st.stdSys.Ψ '' Metric.ball (0 : Cn n) (3 * st.R1 / 2)) :=
    isOpen_stdSys_image_of_subset st Metric.isOpen_ball hsub32
  have hU2 : IsOpen (st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * st.R1)) :=
    isOpen_stdSys_image_of_subset st Metric.isOpen_ball hsub2
  obtain ⟨theta, hθ_sm, hθ_cs, hθ_supp, hθ_nn, hθ_le, hθ_one⟩ :=
    C87.exists_contDiff_cutoff_of_isCompact hK0 hU0 (Set.image_mono hsub12)
  have hθ_sub_U1 : tsupport theta ⊆ st.stdSys.Ψ '' Metric.ball (0 : Cn n) (3 * st.R1 / 2) :=
    hθ_supp.trans (Set.image_mono (Metric.ball_subset_ball (by linarith)))
  obtain ⟨chi, hχ_sm, hχ_cs, hχ_supp, hχ_nn, hχ_le, hχ_one⟩ :=
    C87.exists_contDiff_cutoff_of_isCompact hθ_cs hU1 hθ_sub_U1
  have hχ_sub_U2 : tsupport chi ⊆ st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * st.R1) :=
    hχ_supp.trans (Set.image_mono (Metric.ball_subset_ball (by linarith)))
  obtain ⟨tildeChi, hχt_sm, hχt_cs, hχt_supp, hχt_nn, hχt_le, hχt_one⟩ :=
    C87.exists_contDiff_cutoff_of_isCompact hχ_cs hU2 hχ_sub_U2
  exact ⟨theta, chi, tildeChi, hθ_sm, hχ_sm, hχt_sm, hθ_cs, hχ_cs, hχt_cs,
    hθ_nn, hθ_le, hχ_nn, hχ_le, hχt_nn, hχt_le, hθ_one, hχ_one, hχt_one, hχt_supp⟩

/-- [c83:aux:W9-admissible-const] Standing admissible-constant data and fixed cutoffs `(θ, χ, χ̃)`
for integer `m ≥ 0` on `fs : familyStanding n p q`, syntactically independent of `σ`: bundles
`θ, χ, χ̃ ∈ C_c^∞(ℝ^{2n})` with values in `[0, 1]` satisfying `θ = 1` on `Ψ(closedBall 0 (R₁ / 2))`,
`χ = 1` on `supp θ`, `χ̃ = 1` on `supp χ`, and `supp χ̃ ⊆ Ψ(B_{2 R₁}(0))`, the smooth normal-algebra
matrix coefficients `ops` on `Ψ(U_c)`, and the positive sequence `M_N > 0` (`N ∈ ℕ`) of
`c83:aux:W9-cutoff-chain` (Convention 21.7). -/
structure admissibleConstants {n p q : ℕ} (fs : familyStanding n p q) (m : ℕ) where
  /-- Inner fixed cutoff `θ ∈ C_c^∞(ℝ^{2n})` equal to `1` on `Ψ(closedBall 0 (R₁ / 2))`. -/
  theta : C87.ChartSpace n → ℝ
  /-- Middle fixed cutoff `χ ∈ C_c^∞(ℝ^{2n})` equal to `1` on `supp θ`. -/
  chi : C87.ChartSpace n → ℝ
  /-- Outer fixed cutoff `χ̃ ∈ C_c^∞(ℝ^{2n})` equal to `1` on `supp χ` with `supp χ̃ ⊆ Ψ(B_{2 R₁})`. -/
  tildeChi : C87.ChartSpace n → ℝ
  smooth_theta : ContDiff ℝ ∞ theta
  smooth_chi : ContDiff ℝ ∞ chi
  smooth_tildeChi : ContDiff ℝ ∞ tildeChi
  compactSupport_theta : HasCompactSupport theta
  compactSupport_chi : HasCompactSupport chi
  compactSupport_tildeChi : HasCompactSupport tildeChi
  theta_nonneg : ∀ y, 0 ≤ theta y
  theta_le_one : ∀ y, theta y ≤ 1
  chi_nonneg : ∀ y, 0 ≤ chi y
  chi_le_one : ∀ y, chi y ≤ 1
  tildeChi_nonneg : ∀ y, 0 ≤ tildeChi y
  tildeChi_le_one : ∀ y, tildeChi y ≤ 1
  theta_eq_one :
    ∀ y ∈ fs.st.stdSys.Ψ '' Metric.closedBall (0 : Cn n) (fs.st.R1 / 2), theta y = 1
  chi_eq_one : ∀ y ∈ tsupport theta, chi y = 1
  tildeChi_eq_one : ∀ y ∈ tsupport chi, tildeChi y = 1
  tsupport_tildeChi_sub :
    tsupport tildeChi ⊆ fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * fs.st.R1)
  /-- Smooth normal-algebra matrix coefficients on `Ψ(U_c)` (`c83:aux:W9-normal-algebra`). -/
  ops : NormalAlgebraMatrixData n p q
  smooth_ops : ops.SmoothOn (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)
  /-- Admissible derivative-bound sequence `M_N > 0` (`N ∈ ℕ`, `c83:aux:W9-cutoff-chain`). -/
  M : ℕ → ℝ
  M_pos : ∀ N : ℕ, 0 < M N

/-- UpperCamelCase alias for `Catlin.C83.W9.admissibleConstants`. -/
abbrev AdmissibleConstants {n p q : ℕ} (fs : familyStanding n p q) (m : ℕ) :=
  admissibleConstants fs m

namespace admissibleConstants

variable {n p q : ℕ} {fs : familyStanding n p q} {m : ℕ} (ac : admissibleConstants fs m)

/-- Unconditional default constructor for `admissibleConstants fs m` using Urysohn cutoffs
`exists_fixedCutoffs fs.st`, `ops := 0`, and `M_N := 1` (witnessing non-vacuity for any
`fs : familyStanding n p q`). -/
noncomputable def mkDefault (fs : familyStanding n p q) (m : ℕ) : admissibleConstants fs m :=
  let hex := exists_fixedCutoffs fs.st
  let theta := hex.choose
  let hex1 := hex.choose_spec
  let chi := hex1.choose
  let hex2 := hex1.choose_spec
  let tildeChi := hex2.choose
  let h := hex2.choose_spec
  { theta := theta
    chi := chi
    tildeChi := tildeChi
    smooth_theta := h.1
    smooth_chi := h.2.1
    smooth_tildeChi := h.2.2.1
    compactSupport_theta := h.2.2.2.1
    compactSupport_chi := h.2.2.2.2.1
    compactSupport_tildeChi := h.2.2.2.2.2.1
    theta_nonneg := h.2.2.2.2.2.2.1
    theta_le_one := h.2.2.2.2.2.2.2.1
    chi_nonneg := h.2.2.2.2.2.2.2.2.1
    chi_le_one := h.2.2.2.2.2.2.2.2.2.1
    tildeChi_nonneg := h.2.2.2.2.2.2.2.2.2.2.1
    tildeChi_le_one := h.2.2.2.2.2.2.2.2.2.2.2.1
    theta_eq_one := h.2.2.2.2.2.2.2.2.2.2.2.2.1
    chi_eq_one := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    tildeChi_eq_one := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    tsupport_tildeChi_sub := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    ops := NormalAlgebraMatrixData.zero n p q
    smooth_ops := NormalAlgebraMatrixData.smoothOn_zero n p q _
    M := fun _ => 1
    M_pos := fun _ => zero_lt_one }

/-- `d_{pq} = \binom{n}{p} \max\{\binom{n}{q-1}, \binom{n}{q}, \binom{n}{q+1}\}`
(`c83:aux:W9-admissible-const`). -/
def dpq (_ : admissibleConstants fs m) : ℕ :=
  dpqW9 n p q

theorem dpq_pos : 0 < ac.dpq :=
  dpqW9_pos fs.st.hp fs.st.hq_le

theorem card_formIdx_pred_le_dpq : Fintype.card (FormIdx n p (q - 1)) ≤ ac.dpq :=
  card_formIdx_pred_le_dpqW9 n p q

theorem card_formIdx_curr_le_dpq : Fintype.card (FormIdx n p q) ≤ ac.dpq :=
  card_formIdx_curr_le_dpqW9 n p q

theorem card_formIdx_succ_le_dpq : Fintype.card (FormIdx n p (q + 1)) ≤ ac.dpq :=
  card_formIdx_succ_le_dpqW9 n p q

/-- `Λ₀ = max {1, L_Ψ R_S}` (`c83:aux:W9-admissible-const`). -/
noncomputable def Lambda0 (_ : admissibleConstants fs m) : ℝ :=
  constLambda0 fs.st.LPsi fs.RS

theorem one_le_Lambda0 : 1 ≤ ac.Lambda0 :=
  one_le_constLambda0 _ _

theorem Lambda0_pos : 0 < ac.Lambda0 :=
  constLambda0_pos _ _

theorem LPsi_mul_RS_le_Lambda0 : fs.st.LPsi * fs.RS ≤ ac.Lambda0 :=
  mul_le_constLambda0 _ _

/-- `B = (sup_{Ψ(closedBall 0 (R₀/2))} ∑_{j, i} |b_{ji}|²)^{1/2} > 0`
(`c83:aux:W9-admissible-const`, `c83:aux:W9-amp-base`). -/
noncomputable def B (_ : admissibleConstants fs m) : ℝ :=
  constBFrame fs.st

theorem B_pos : 0 < ac.B :=
  constBFrame_pos fs.st

/-- `ν_W = ‖W‖_g` (`c83:aux:W9-admissible-const`). -/
noncomputable def nuW (_ : admissibleConstants fs m) (W : PQForm n p q) : ℝ :=
  fs.st.S.l2Norm W

theorem nuW_nonneg (W : PQForm n p q) : 0 ≤ ac.nuW W :=
  Real.sqrt_nonneg _

/-- Scalar multiplier bracket `β_r[c] = d_{pq} 2^{|r| / 2} β_r(χ̃ c)`
(`c83:aux:W9-admissible-const`). -/
noncomputable def betaBracketScalar (r : ℝ) (c : C87.ChartSpace n → ℂ) : ℝ :=
  (ac.dpq : ℝ) * (2 : ℝ) ^ (|r| / 2 : ℝ) * multBeta r (tildeChiMul ac.tildeChi c)

/-- Matrix multiplier bracket `β_r[C] = d_{pq} 2^{|r| / 2} max_{a, b} β_r(χ̃ C_{ab})`
(`c83:aux:W9-admissible-const`). -/
noncomputable def betaBracketMatrix {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (r : ℝ) (C : C87.ChartSpace n → Matrix I₁ I₂ ℂ) : ℝ :=
  (ac.dpq : ℝ) * (2 : ℝ) ^ (|r| / 2 : ℝ) *
    multBetaMatrix r (tildeChiMulMatrix ac.tildeChi C)

/-- Scalar commutator bracket `γ_{s,r}[c] = d_{pq} |s| 2^{(|s-1| + |r|) / 2} γ_{s,r}(χ̃ c)`
(`c83:aux:W9-admissible-const`). -/
noncomputable def gammaBracketScalar (s r : ℝ) (c : C87.ChartSpace n → ℂ) : ℝ :=
  (ac.dpq : ℝ) * |s| * (2 : ℝ) ^ ((|s - 1| + |r|) / 2 : ℝ) *
    commGamma s r (tildeChiMul ac.tildeChi c)

/-- Matrix commutator bracket
`γ_{s,r}[C] = d_{pq} |s| 2^{(|s-1| + |r|) / 2} max_{a, b} γ_{s,r}(χ̃ C_{ab})`
(`c83:aux:W9-admissible-const`). -/
noncomputable def gammaBracketMatrix {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (s r : ℝ) (C : C87.ChartSpace n → Matrix I₁ I₂ ℂ) : ℝ :=
  (ac.dpq : ℝ) * |s| * (2 : ℝ) ^ ((|s - 1| + |r|) / 2 : ℝ) *
    commGammaMatrix s r (tildeChiMulMatrix ac.tildeChi C)

theorem betaBracketScalar_nonneg (r : ℝ) (c : C87.ChartSpace n → ℂ) :
    0 ≤ ac.betaBracketScalar r c := by
  unfold betaBracketScalar
  have := multBeta_nonneg r (tildeChiMul ac.tildeChi c)
  positivity

theorem betaBracketMatrix_nonneg {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (r : ℝ) (C : C87.ChartSpace n → Matrix I₁ I₂ ℂ) :
    0 ≤ ac.betaBracketMatrix r C := by
  unfold betaBracketMatrix
  have := multBetaMatrix_nonneg r (tildeChiMulMatrix ac.tildeChi C)
  positivity

theorem gammaBracketScalar_nonneg (s r : ℝ) (c : C87.ChartSpace n → ℂ) :
    0 ≤ ac.gammaBracketScalar s r c := by
  unfold gammaBracketScalar
  have := commGamma_nonneg s r (tildeChiMul ac.tildeChi c)
  positivity

theorem gammaBracketMatrix_nonneg {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (s r : ℝ) (C : C87.ChartSpace n → Matrix I₁ I₂ ℂ) :
    0 ≤ ac.gammaBracketMatrix s r C := by
  unfold gammaBracketMatrix
  have := commGammaMatrix_nonneg s r (tildeChiMulMatrix ac.tildeChi C)
  positivity

/-! ### Support chain, smoothness of `χ̃ b`, Fermat derivative vanishing, and commutator identities -/

theorem tsupport_chi_subset_tsupport_tildeChi :
    tsupport ac.chi ⊆ tsupport ac.tildeChi := by
  intro y hy
  exact subset_tsupport ac.tildeChi (Function.mem_support.mpr (by
    rw [ac.tildeChi_eq_one y hy]; exact one_ne_zero))

theorem tsupport_theta_subset_tsupport_chi :
    tsupport ac.theta ⊆ tsupport ac.chi := by
  intro y hy
  exact subset_tsupport ac.chi (Function.mem_support.mpr (by
    rw [ac.chi_eq_one y hy]; exact one_ne_zero))

theorem tsupport_chi_sub :
    tsupport ac.chi ⊆ fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (2 * fs.st.R1) :=
  ac.tsupport_chi_subset_tsupport_tildeChi.trans ac.tsupport_tildeChi_sub

theorem tsupport_tildeChi_sub_half_R0 :
    tsupport ac.tildeChi ⊆ chartCompactBall fs.st.stdSys fs.st.R0 :=
  ac.tsupport_tildeChi_sub.trans (Set.image_mono
    (Metric.ball_subset_closedBall.trans
      ((fs.st.closedBall_two_R1_sub.trans Set.inter_subset_right).trans
        Metric.ball_subset_closedBall)))

theorem tsupport_tildeChi_sub_Uc :
    tsupport ac.tildeChi ⊆ fs.st.stdSys.Ψ '' fs.st.stdSys.Uc :=
  ac.tsupport_tildeChi_sub.trans (Set.image_mono (ball_two_R1_subset_Uc fs.st))

theorem tsupport_chi_sub_V :
    tsupport ac.chi ⊆ fs.st.stdSys.Ψ '' fs.st.V :=
  ac.tsupport_chi_sub.trans (Set.image_mono
    (Metric.ball_subset_closedBall.trans
      (fs.st.closedBall_two_R1_sub.trans Set.inter_subset_left)))

theorem theta_eq_one_on_quarter_R1 {y : C87.ChartSpace n}
    (hy : y ∈ fs.st.stdSys.Ψ '' Metric.ball (0 : Cn n) (fs.st.R1 / 4)) :
    ac.theta y = 1 :=
  ac.theta_eq_one y ((Set.image_mono
    ((Metric.ball_subset_ball (by linarith [fs.st.R1_pos])).trans
      Metric.ball_subset_closedBall)) hy)

/-- `(1 - χ(y)) θ(y) = 0` everywhere (`c83:aux:W9-amp-step` Step 7). -/
theorem one_sub_chi_mul_theta_eq_zero (y : C87.ChartSpace n) :
    (1 - ac.chi y) * ac.theta y = 0 := by
  by_cases h0 : ac.theta y = 0
  · simp [h0]
  · have hy : y ∈ tsupport ac.theta := subset_tsupport ac.theta (Function.mem_support.mpr h0)
    rw [ac.chi_eq_one y hy, sub_self, zero_mul]

/-- Smoothness of `χ̃ b` for any `b` smooth on `Ψ(U_c)` (`c83:aux:W9-admissible-const`). -/
theorem contDiff_tildeChiMul_of_Uc {b : C87.ChartSpace n → ℂ}
    (hb : ContDiffOn ℝ ∞ b (fs.st.stdSys.Ψ '' fs.st.stdSys.Uc)) :
    ContDiff ℝ ∞ (tildeChiMul ac.tildeChi b) :=
  contDiff_tildeChiMul ac.smooth_tildeChi fs.st.stdSys.isOpen_image ac.tsupport_tildeChi_sub_Uc hb

/-- Fermat's theorem on `χ̃ ≤ 1`: at every point `y` where `χ̃(y) = 1`, `fderiv ℝ χ̃ y = 0`
(justifying `∂_t(χ̃ a) = χ̃ ∂_t a` on `{χ̃ = 1}` in `c83:aux:W9-amp-pairing` Step 11). -/
theorem fderiv_tildeChi_eq_zero_of_eq_one {y : C87.ChartSpace n} (hy : ac.tildeChi y = 1) :
    fderiv ℝ ac.tildeChi y = 0 := by
  have hmax : IsLocalMax ac.tildeChi y := by
    refine Filter.Eventually.of_forall fun w => ?_
    show ac.tildeChi w ≤ ac.tildeChi y
    rw [hy]
    exact ac.tildeChi_le_one w
  exact hmax.fderiv_eq_zero

theorem partialNormal_tildeChi_eq_zero_of_eq_one {y : C87.ChartSpace n}
    (hy : ac.tildeChi y = 1) :
    C87.partialNormal ac.tildeChi y = 0 := by
  unfold C87.partialNormal
  rw [ac.fderiv_tildeChi_eq_zero_of_eq_one hy]
  simp

/-- Commutator localization identity of Convention 21.7 (`c83:aux:W9-admissible-const`):
if `h` vanishes outside `{χ̃ = 1}` and `ζ` vanishes outside `{χ̃ = 1}`, then
`ζ [Λ^s, b] h = ζ [Λ^s, χ̃ b] h`. -/
theorem zeta_commBessel_tildeChiMul_eq (s : ℝ) (b h ζ : C87.ChartSpace n → ℂ)
    (hh : ∀ w, ac.tildeChi w ≠ 1 → h w = 0)
    (hζ : ∀ w, ac.tildeChi w ≠ 1 → ζ w = 0) :
    (fun y => ζ y * commBessel s b h y) =
      fun y => ζ y * commBessel s (tildeChiMul ac.tildeChi b) h y := by
  have hmul : (fun w => tildeChiMul ac.tildeChi b w * h w) = fun w => b w * h w := by
    funext w
    by_cases hw : ac.tildeChi w = 1
    · simp [tildeChiMul, hw]
    · simp [hh w hw]
  funext y
  by_cases hy : ac.tildeChi y = 1
  · rw [commBessel, commBessel, hmul]
    simp [tildeChiMul, hy]
  · simp [hζ y hy]

/-- Specialization `χ [Λ^s, b] h = χ [Λ^s, χ̃ b] h` when `h` vanishes outside `{χ̃ = 1}`
(`c83:aux:W9-admissible-const`). -/
theorem chi_commBessel_tildeChiMul_eq (s : ℝ) (b h : C87.ChartSpace n → ℂ)
    (hh : ∀ w, ac.tildeChi w ≠ 1 → h w = 0) :
    (fun y => (ac.chi y : ℂ) * commBessel s b h y) =
      fun y => (ac.chi y : ℂ) * commBessel s (tildeChiMul ac.tildeChi b) h y := by
  refine ac.zeta_commBessel_tildeChiMul_eq s b h (fun y => (ac.chi y : ℂ)) hh fun w hw => ?_
  have hnot : w ∉ tsupport ac.chi := fun hmem => hw (ac.tildeChi_eq_one w hmem)
  simp [image_eq_zero_of_notMem_tsupport hnot]

end admissibleConstants

/-! ### Degenerate-case emptiness lemmas -/

theorem isEmpty_admissibleConstants_dim_zero (p q m : ℕ) (fs : familyStanding 0 p q) :
    IsEmpty (admissibleConstants fs m) :=
  ⟨fun _ => (isEmpty_familyStanding_dim_zero p q).false fs⟩

theorem isEmpty_admissibleConstants_dim_one (p q m : ℕ) (fs : familyStanding 1 p q) :
    IsEmpty (admissibleConstants fs m) :=
  ⟨fun _ => (isEmpty_familyStanding_dim_one p q).false fs⟩

theorem isEmpty_admissibleConstants_zero_q (n p m : ℕ) (fs : familyStanding n p 0) :
    IsEmpty (admissibleConstants fs m) :=
  ⟨fun _ => (isEmpty_familyStanding_zero_q n p).false fs⟩

theorem isEmpty_admissibleConstants_q_ge {n p q : ℕ} (hq : n ≤ q) (m : ℕ)
    (fs : familyStanding n p q) : IsEmpty (admissibleConstants fs m) :=
  ⟨fun _ => (isEmpty_familyStanding_q_ge hq).false fs⟩

end AdmissibleConstantsBundle

end Catlin.C83.W9

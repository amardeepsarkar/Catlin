import Catlin.C87.W7bc.ConstantOrder
import Catlin.C87.W7bb.NormalPureJet
import Catlin.C87.W7bb.NormalLevi
import Catlin.C87.W7bb.Shear
import Catlin.C87.W7bb.NearIdComp
import Catlin.C87.W7ba.Naturality
import Catlin.Standard.Holomorphic.CauchyEstimates
import Catlin.Standard.Calculus.MeanValue
import Catlin.Cited.FaaDiBruno
import Catlin.Cited.DetLeibniz

set_option autoImplicit false

open scoped ContDiff ComplexConjugate
open Catlin Catlin.C87

namespace Catlin.C87.W7b

/-! ### 1. Constants for `Catlin.C87.W7b.renormalize` -/

private noncomputable def renCcomp (n T : ℕ) : ℝ :=
  (nearIdComp n T).choose

private theorem one_le_renCcomp (n T : ℕ) : 1 ≤ renCcomp n T :=
  (nearIdComp n T).choose_spec.1

private noncomputable def renCN1 (n T : ℕ) (M : ℝ) : ℝ :=
  (normalPureJet n (max T 2) (by omega)).choose_spec.choose M

private theorem renCN1_pos (n T : ℕ) (M : ℝ) : 0 < renCN1 n T M :=
  (normalPureJet n (max T 2) (by omega)).choose_spec.choose_spec.2.1 M

private noncomputable def renCN2 (n T : ℕ) (M : ℝ) : ℝ :=
  (normalLevi n (max T 2) (by omega)).choose_spec.choose M

private theorem renCN2_pos (n T : ℕ) (M : ℝ) : 0 < renCN2 n T M :=
  (normalLevi n (max T 2) (by omega)).choose_spec.choose_spec.2.1 M

/-- Cumulative prefix sum `∑_{j=0}^m K.B.C j` handling potentially non-monotone `K.B.C`. -/
private noncomputable def renKsum (K : ConstPackage) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), K.B.C j

private theorem renKsum_pos (K : ConstPackage) (m : ℕ) : 0 < renKsum K m := by
  have h0 : K.B.C 0 ≤ renKsum K m := by
    unfold renKsum
    exact Finset.single_le_sum (fun j _ => (K.B.C_pos j).le)
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))
  exact lt_of_lt_of_le (K.B.C_pos 0) h0

private theorem le_renKsum (K : ConstPackage) {j m : ℕ} (hjm : j ≤ m) :
    K.B.C j ≤ renKsum K m := by
  unfold renKsum
  exact Finset.single_le_sum (fun l _ => (K.B.C_pos l).le)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjm))

private theorem renKsum_mono (K : ConstPackage) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    renKsum K m₁ ≤ renKsum K m₂ := by
  unfold renKsum
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ h)) (fun j _ _ => (K.B.C_pos j).le)

/-- Uniform bound on all Wirtinger derivatives of `r_i` (`i = 0` or `p+1 ≤ i < μ`) up to order
`T + 2` on `closedPolydiscR n 1`. -/
private noncomputable def renMr (n T : ℕ) (K : ConstPackage) : ℝ :=
  renKsum K (T + 2) + (n : ℝ) + 2

private theorem two_le_renMr (n T : ℕ) (K : ConstPackage) : 2 ≤ renMr n T K := by
  have hpos := renKsum_pos K (T + 2)
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold renMr
  linarith

/-- Universal Cauchy bound on derivatives of `G` up to order `T + 1` when `‖G - id‖_{C^T(P̄_4)} ≤ 1`. -/
private noncomputable def renMG (T : ℕ) : ℝ :=
  (((T + 1).factorial : ℝ) * 5)

private theorem five_le_renMG (T : ℕ) : 5 ≤ renMG T := by
  have hfac : (1 : ℝ) ≤ ((T + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (T + 1)
  unfold renMG
  linarith

/-- Uniform `C^{T+1}({0})` bound for `(r_i ∘ τ_{w₀}) ∘ H_j` when `|w₀|_∞ ≤ 1/2` and `‖H_j - id‖_{C^T(P̄_4)} ≤ 1`. -/
private noncomputable def renMunif (n T : ℕ) (K : ConstPackage) : ℝ :=
  (Catlin.Cited.faaDiBrunoBound n (T + 1) : ℝ) ^ 2 * renMr n T K * (renMG T) ^ (T + 1)

private theorem renMunif_pos (n T : ℕ) (K : ConstPackage) : 0 < renMunif n T K := by
  have h1 : (0 : ℝ) < (Catlin.Cited.faaDiBrunoBound n (T + 1) : ℝ) := by
    exact_mod_cast Catlin.Cited.faaDiBrunoBound_pos n (T + 1)
  have h2 : 0 < renMr n T K := lt_of_lt_of_le (by norm_num) (two_le_renMr n T K)
  have h3 : 0 < renMG T := lt_of_lt_of_le (by norm_num) (five_le_renMG T)
  unfold renMunif
  positivity

private noncomputable def renCpert (n T : ℕ) (K : ConstPackage) : ℝ :=
  max (renCN1 n T (renMunif n T K)) (renCN2 n T (renMunif n T K))

private theorem renCpert_pos (n T : ℕ) (K : ConstPackage) : 0 < renCpert n T K :=
  lt_of_lt_of_le (renCN1_pos n T (renMunif n T K)) (le_max_left _ _)

private noncomputable def renCdiff (n T : ℕ) (K : ConstPackage) : ℝ :=
  max (2 * (n : ℝ) * renMr n T K)
    ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * renMr n T K * (T : ℝ) * (2 : ℝ) ^ T) + 1

private theorem one_le_renCdiff (n T : ℕ) (K : ConstPackage) : 1 ≤ renCdiff n T K := by
  have hnn : 0 ≤ max (2 * (n : ℝ) * renMr n T K)
      ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * renMr n T K * (T : ℝ) * (2 : ℝ) ^ T) := by
    have hmr : 0 ≤ renMr n T K := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_renMr n T K)
    exact le_max_of_le_left (by positivity)
  unfold renCdiff
  linarith

private noncomputable def renBarr (n T : ℕ) (K : ConstPackage) : ℕ → ℝ
  | 0 => 0
  | j + 1 =>
      max 1 (renCpert n T K * renCdiff n T K * (1 + renBarr n T K j)) +
        renCcomp n T * renBarr n T K j

private theorem renBarr_nonneg (n T : ℕ) (K : ConstPackage) : ∀ j : ℕ, 0 ≤ renBarr n T K j
  | 0 => le_rfl
  | j + 1 => by
    have ih := renBarr_nonneg n T K j
    have hc := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCcomp n T)
    unfold renBarr
    positivity

private theorem renBarr_mono (n T : ℕ) (K : ConstPackage) : Monotone (renBarr n T K) := by
  refine monotone_nat_of_le_succ fun j => ?_
  have hnn := renBarr_nonneg n T K j
  have hc := one_le_renCcomp n T
  have hmax : (0 : ℝ) ≤ max 1 (renCpert n T K * renCdiff n T K * (1 + renBarr n T K j)) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
  have hmul : renBarr n T K j ≤ renCcomp n T * renBarr n T K j :=
    le_mul_of_one_le_left hnn hc
  change renBarr n T K j ≤
    max 1 (renCpert n T K * renCdiff n T K * (1 + renBarr n T K j)) + renCcomp n T * renBarr n T K j
  linarith

private noncomputable def renCNarr (n T : ℕ) (K : ConstPackage) (j : ℕ) : ℝ :=
  max 1 (renCpert n T K * renCdiff n T K * (1 + renBarr n T K j))

private theorem renCNarr_mono (n T : ℕ) (K : ConstPackage) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂) :
    renCNarr n T K j₁ ≤ renCNarr n T K j₂ := by
  unfold renCNarr
  refine max_le_max le_rfl ?_
  have hcp := (renCpert_pos n T K).le
  have hcd := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCdiff n T K)
  gcongr
  exact renBarr_mono n T K h

private noncomputable def renCN (n T : ℕ) (K : ConstPackage) : ℝ :=
  renCNarr n T K n

private theorem one_le_renCN (n T : ℕ) (K : ConstPackage) : 1 ≤ renCN n T K :=
  le_max_left _ _

private noncomputable def renCren (n T : ℕ) (K : ConstPackage) : ℝ :=
  (n : ℝ) * renCcomp n T * renCN n T K + 1

private theorem one_le_renCren (n T : ℕ) (K : ConstPackage) : 1 ≤ renCren n T K := by
  have h1 : 0 ≤ (n : ℝ) * renCcomp n T * renCN n T K := by
    have hc : 0 ≤ renCcomp n T := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCcomp n T)
    have hn : 0 ≤ renCN n T K := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCN n T K)
    positivity
  unfold renCren
  linarith

private noncomputable def renMhol (m : ℕ) : ℝ :=
  (((m + 1).factorial : ℝ) * 5)

private theorem five_le_renMhol (m : ℕ) : 5 ≤ renMhol m := by
  have hfac : (1 : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (m + 1)
  unfold renMhol
  linarith

private noncomputable def renBoundC (n : ℕ) (K : ConstPackage) (m : ℕ) : ℝ :=
  (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
    max (renKsum K m + 4 * (n : ℝ) + 4)
      ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) *
    (renMhol m) ^ m + 4 * (n : ℝ) + 4

private theorem renBoundC_pos (n : ℕ) (K : ConstPackage) (m : ℕ) : 0 < renBoundC n K m := by
  have h1 : (0 : ℝ) < (Catlin.Cited.faaDiBrunoBound n m : ℝ) := by
    exact_mod_cast Catlin.Cited.faaDiBrunoBound_pos n m
  have h2 : 0 < renKsum K m + 4 * (n : ℝ) + 4 := by
    have := renKsum_pos K m
    positivity
  have h3 : 0 < renMhol m := lt_of_lt_of_le (by norm_num) (five_le_renMhol m)
  have hmax : 0 < max (renKsum K m + 4 * (n : ℝ) + 4)
      ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) := lt_of_lt_of_le h2 (le_max_left _ _)
  unfold renBoundC
  positivity

private noncomputable def renFren (n : ℕ) (K : ConstPackage) : ConstPackage where
  B :=
    { C := renBoundC n K
      C_pos := renBoundC_pos n K
      C_iii := max (2 * K.B.C_iii) (2 * (n : ℝ) * K.B.C_iii * K.B.C_ord)
      c_iii := K.B.c_iii / 2
      C_ord := K.B.C_ord
      C_x := 1
      c_viii := K.B.c_viii / 2
      C_viii := 2 * K.B.C_viii
      c_xi := K.B.c_xi / 2
      C_xi := 2 * K.B.C_xi
      one_le_C_iii := by
        have : 1 ≤ 2 * K.B.C_iii := by linarith [K.B.one_le_C_iii]
        exact this.trans (le_max_left _ _)
      c_iii_pos := half_pos K.B.c_iii_pos
      c_iii_le_one := by linarith [K.B.c_iii_le_one]
      one_le_C_ord := K.B.one_le_C_ord
      one_le_C_x := le_rfl
      c_viii_pos := half_pos K.B.c_viii_pos
      c_viii_le_one := by linarith [K.B.c_viii_le_one]
      one_le_C_viii := by linarith [K.B.one_le_C_viii]
      c_xi_pos := half_pos K.B.c_xi_pos
      c_xi_le_one := by linarith [K.B.c_xi_le_one]
      one_le_C_xi := by linarith [K.B.one_le_C_xi] }
  hCx := rfl
  c_Pi := K.c_Pi / 2
  c_Pi_pos := half_pos K.c_Pi_pos
  c_Pi_le_one := by linarith [K.c_Pi_le_one]
  c_piv := K.c_piv / 2
  c_piv_pos := half_pos K.c_piv_pos

/-- Recursive bound on Wirtinger derivatives of order `≤ m` of `evalListDdbar (cplx r₁) Ls` on
`closedPolydiscR n 1` for a list `Ls` of length `2 ≤ Ls.length ≤ l`. -/
private noncomputable def renEvalListBound (n : ℕ) (K : ConstPackage) : ℕ → ℕ → ℝ
  | 0, m => 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2
  | 1, m => 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2
  | 2, m => 2 * (n : ℝ) ^ 2 * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2
  | l + 3, m => 2 * (n : ℝ) * (2 : ℝ) ^ m * renKsum K m * renEvalListBound n K (l + 2) (m + 1)

private theorem renEvalListBound_pos_of_pos {n : ℕ} (hn : 0 < n) (K : ConstPackage) :
    ∀ l m : ℕ, 0 < renEvalListBound n K l m := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro m
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hk_pos : ∀ r, 0 < renKsum K r := renKsum_pos K
    match l with
    | 0 | 1 | 2 =>
      unfold renEvalListBound
      have hr : 0 < renKsum K (m + 2) + (n : ℝ) + 2 := by linarith [hk_pos (m + 2)]
      exact mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos hn_pos 2))
        (pow_pos (by norm_num) m)) hr) (pow_pos (hk_pos m) 2)
    | l' + 3 =>
      unfold renEvalListBound
      have hsub := ih (l' + 2) (by omega) (m + 1)
      have hk := hk_pos m
      positivity

private theorem renEvalListBound_nonneg (n : ℕ) (K : ConstPackage) :
    ∀ l m : ℕ, 0 ≤ renEvalListBound n K l m := by
  intro l m
  by_cases hn : n = 0
  · subst hn
    cases l with
    | zero => simp [renEvalListBound]
    | succ l' =>
      cases l' with
      | zero => simp [renEvalListBound]
      | succ l'' =>
        cases l'' with
        | zero => simp [renEvalListBound]
        | succ l''' => simp [renEvalListBound]
  · exact (renEvalListBound_pos_of_pos (Nat.pos_of_ne_zero hn) K l m).le

private noncomputable def renGradXi (n T : ℕ) (K : ConstPackage) : ℝ :=
  2 * (n : ℝ) * (∑ l ∈ Finset.range (T + 1), renEvalListBound n K l 1) + 1

private theorem one_le_renGradXi (n T : ℕ) (K : ConstPackage) : 1 ≤ renGradXi n T K := by
  have hsum : 0 ≤ ∑ l ∈ Finset.range (T + 1), renEvalListBound n K l 1 :=
    Finset.sum_nonneg fun l _ => renEvalListBound_nonneg n K l 1
  unfold renGradXi
  have : 0 ≤ 2 * (n : ℝ) * (∑ l ∈ Finset.range (T + 1), renEvalListBound n K l 1) := by positivity
  linarith

private noncomputable def renPivSlope (n : ℕ) (K : ConstPackage) : ℝ :=
  2 * (n : ℝ) ^ 2 * (2 : ℝ) * renKsum K 1 * (renKsum K 2 + 2) + 1

private theorem one_le_renPivSlope (n : ℕ) (K : ConstPackage) : 1 ≤ renPivSlope n K := by
  have hk1 := (renKsum_pos K 1).le
  have hk2 := (renKsum_pos K 2).le
  unfold renPivSlope
  have : 0 ≤ 2 * (n : ℝ) ^ 2 * (2 : ℝ) * renKsum K 1 * (renKsum K 2 + 2) := by positivity
  linarith

private noncomputable def renDetSlope (n T : ℕ) (K : ConstPackage) : ℝ :=
  ((n.factorial : ℝ) * ((n : ℝ) + 1) ^ 2 * (K.B.C 0 + 1) ^ n * K.B.C 0 +
    ((n : ℝ) + 1) * K.B.C 0 + 1) * renCren n T K

private theorem renDetSlope_pos (n T : ℕ) (K : ConstPackage) : 0 < renDetSlope n T K := by
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.succ_pos n
  have hc0 : 0 < K.B.C 0 := K.B.C_pos 0
  have hc01 : 0 < K.B.C 0 + 1 := by linarith
  have hcren : 0 < renCren n T K := lt_of_lt_of_le zero_lt_one (one_le_renCren n T K)
  have h1 : 0 < (n.factorial : ℝ) * ((n : ℝ) + 1) ^ 2 * (K.B.C 0 + 1) ^ n * K.B.C 0 := by positivity
  have h2 : 0 < ((n : ℝ) + 1) * K.B.C 0 := by positivity
  unfold renDetSlope
  nlinarith

private noncomputable def renEtaRen (n T : ℕ) (K : ConstPackage) : ℝ :=
  min (1 / 2)
    (min (1 / (2 * renCdiff n T K * (1 + renBarr n T K n)))
      (min (1 / (((n : ℝ) + 1) * renCN n T K))
        (min (1 / (2 * ((n : ℝ) + 1) * renCren n T K))
          (min (min 1 (K.B.c_viii / 2) / renDetSlope n T K)
            (min (K.B.c_xi / (2 * renGradXi n T K))
              (K.c_piv / (2 * renPivSlope n K)))))))

private theorem renEtaRen_pos (n T : ℕ) (K : ConstPackage) : 0 < renEtaRen n T K := by
  have hcd := lt_of_lt_of_le zero_lt_one (one_le_renCdiff n T K)
  have hb := renBarr_nonneg n T K n
  have hcn := lt_of_lt_of_le zero_lt_one (one_le_renCN n T K)
  have hcren := lt_of_lt_of_le zero_lt_one (one_le_renCren n T K)
  have hdet := renDetSlope_pos n T K
  have hc8 := K.B.c_viii_pos
  have hc11 := K.B.c_xi_pos
  have hxi := lt_of_lt_of_le zero_lt_one (one_le_renGradXi n T K)
  have hpiv := K.c_piv_pos
  have hps := lt_of_lt_of_le zero_lt_one (one_le_renPivSlope n K)
  unfold renEtaRen
  refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))))
  · positivity
  · positivity
  · positivity
  · exact div_pos (lt_min zero_lt_one (half_pos hc8)) hdet
  · positivity
  · positivity

/-! ### 2. Wirtinger, Leibniz, MVT, Cauchy, and Faà di Bruno helpers -/

private theorem midxFact_le_factorial_midxAbs {n : ℕ} (α : Fin n → ℕ) :
    midxFact α ≤ (midxAbs α).factorial := by
  have key : ∀ s : Finset (Fin n),
      (∏ i ∈ s, (α i).factorial) ≤ (∑ i ∈ s, α i).factorial := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hmul : (α a).factorial * (∏ i ∈ s, (α i).factorial) ≤
          (α a).factorial * (∑ i ∈ s, α i).factorial :=
        Nat.mul_le_mul_left _ ih
      have hdvd := Nat.factorial_mul_factorial_dvd_factorial_add (α a) (∑ i ∈ s, α i)
      exact hmul.trans (Nat.le_of_dvd (Nat.factorial_pos _) hdvd)
  exact key Finset.univ

private theorem norm_wirt_mul_le {n m : ℕ} {f g : Cn n → ℂ} {U : Set (Cn n)} (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    {z : Cn n} (hz : z ∈ U)
    (hf_bd : ∀ μ ν : Fin n → ℕ, midxAbs μ + midxAbs ν ≤ m → ‖wirt μ ν f z‖ ≤ M₁)
    (hg_bd : ∀ μ ν : Fin n → ℕ, midxAbs μ + midxAbs ν ≤ m → ‖wirt μ ν g z‖ ≤ M₂)
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ m) :
    ‖wirt α β (f * g) z‖ ≤ (2 : ℝ) ^ m * M₁ * M₂ := by
  rw [wirt_mul_on α β hf hg hU (by simp) hz]
  calc ‖∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
        (midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
          wirt μ ν f z * wirt (α - μ) (β - ν) g z‖
      ≤ ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          ‖(midxChoose α μ : ℂ) * (midxChoose β ν : ℂ) *
            wirt μ ν f z * wirt (α - μ) (β - ν) g z‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => norm_sum_le _ _)
    _ = ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          ((midxChoose α μ * midxChoose β ν : ℕ) : ℝ) *
            (‖wirt μ ν f z‖ * ‖wirt (α - μ) (β - ν) g z‖) := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        simp only [norm_mul, Complex.norm_natCast, Nat.cast_mul]
        ring
    _ ≤ ∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          ((midxChoose α μ * midxChoose β ν : ℕ) : ℝ) * (M₁ * M₂) := by
        refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun ν hν => ?_
        have hμα : μ ≤ α := Finset.mem_Iic.mp hμ
        have hνβ : ν ≤ β := Finset.mem_Iic.mp hν
        have h1 : midxAbs μ + midxAbs ν ≤ m :=
          (Nat.add_le_add (Finset.sum_le_sum fun i _ => hμα i)
            (Finset.sum_le_sum fun i _ => hνβ i)).trans hαβ
        have h2 : midxAbs (α - μ) + midxAbs (β - ν) ≤ m := by
          have hs1 : midxAbs (α - μ) ≤ midxAbs α :=
            Finset.sum_le_sum fun i _ => Nat.sub_le (α i) (μ i)
          have hs2 : midxAbs (β - ν) ≤ midxAbs β :=
            Finset.sum_le_sum fun i _ => Nat.sub_le (β i) (ν i)
          exact (Nat.add_le_add hs1 hs2).trans hαβ
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul (hf_bd μ ν h1) (hg_bd (α - μ) (β - ν) h2) (norm_nonneg _) hM₁)
          (Nat.cast_nonneg _)
    _ = ((∑ μ ∈ Finset.Iic α, ∑ ν ∈ Finset.Iic β,
          midxChoose α μ * midxChoose β ν : ℕ) : ℝ) * (M₁ * M₂) := by
        simp_rw [← Finset.sum_mul]
        congr 1
        push_cast
        rfl
    _ = ((2 ^ (midxAbs α + midxAbs β) : ℕ) : ℝ) * (M₁ * M₂) := by
        rw [sum_Iic_midxChoose_mul α β]
    _ ≤ (2 : ℝ) ^ m * M₁ * M₂ := by
        have hpow : (2 : ℝ) ^ (midxAbs α + midxAbs β) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num) hαβ
        push_cast
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hpow (mul_nonneg hM₁ hM₂)

private theorem wirt_zero_fn_all {n : ℕ} (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun _ : Cn n => (0 : ℂ)) z = 0 := by
  have h := congrFun (wirt_const_mul α β (0 : ℂ) (fun _ : Cn n => (1 : ℂ))) z
  simpa using h

private theorem wirt_const_of_pos {n : ℕ} (c : ℂ) {α β : Fin n → ℕ}
    (hpos : 1 ≤ midxAbs α + midxAbs β) (z : Cn n) :
    wirt α β (fun _ : Cn n => c) z = 0 := by
  by_cases hα : α ≠ 0
  · have hex : ∃ j : Fin n, α j ≠ 0 := not_forall.mp fun h => hα (funext h)
    obtain ⟨j, hj⟩ := hex
    let α' : Fin n → ℕ := fun i => if i = j then α i - 1 else α i
    have hαeq : α = α' + Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij; simp only [α', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
      · simp [α', hij]
    rw [hαeq, ← wirt_dz_on j α' β (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ => c) Set.univ)
      isOpen_univ (by simp) (Set.mem_univ z)]
    have hev : dz j (fun _ : Cn n => c) =ᶠ[nhds z] (0 : Cn n → ℂ) :=
      Filter.Eventually.of_forall fun y => dz_const j c y
    rw [wirt_congr_of_eventuallyEq α' β hev]
    exact wirt_zero_fn_all α' β z
  · push Not at hα
    have hβ : β ≠ 0 := by
      intro hβ0
      simp [hα, hβ0] at hpos
    have hex : ∃ j : Fin n, β j ≠ 0 := not_forall.mp fun h => hβ (funext h)
    obtain ⟨j, hj⟩ := hex
    let β' : Fin n → ℕ := fun i => if i = j then β i - 1 else β i
    have hβeq : β = β' + Pi.single j 1 := by
      funext i
      by_cases hij : i = j
      · subst hij; simp only [β', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
      · simp [β', hij]
    rw [hβeq, ← wirt_dzbar_on j α β' (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ => c) Set.univ)
      isOpen_univ (by simp) (Set.mem_univ z)]
    have hev : dzbar j (fun _ : Cn n => c) =ᶠ[nhds z] (0 : Cn n → ℂ) :=
      Filter.Eventually.of_forall fun y => dzbar_const j c y
    rw [wirt_congr_of_eventuallyEq α β' hev]
    exact wirt_zero_fn_all α β' z

private theorem wirt_coord_eq {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun w : Cn n => w k) z =
      if β = 0 then
        if α = 0 then z k
        else if α = Pi.single k 1 then 1 else 0
      else 0 := by
  have hhol : DifferentiableOn ℂ (fun w : Cn n => w k) Set.univ :=
    (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.differentiableOn
  by_cases hβ : β = 0
  · subst hβ
    simp only [↓reduceIte]
    by_cases hα : α = 0
    · subst hα; simp
    · simp only [hα, ↓reduceIte]
      have hex : ∃ j : Fin n, α j ≠ 0 := not_forall.mp fun h => hα (funext h)
      obtain ⟨j, hj⟩ := hex
      let α' : Fin n → ℕ := fun i => if i = j then α i - 1 else α i
      have hαeq : α = α' + Pi.single j 1 := by
        funext i
        by_cases hij : i = j
        · subst hij; simp only [α', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
        · simp [α', hij]
      rw [hαeq, ← wirt_dz_on j α' 0 (hhol.contDiffOn_real isOpen_univ le_rfl) isOpen_univ
        (by simp) (Set.mem_univ z)]
      have hev : dz j (fun w : Cn n => w k) =ᶠ[nhds z] (fun _ => if k = j then (1 : ℂ) else 0) :=
        Filter.Eventually.of_forall fun y => dz_coord j k y
      rw [wirt_congr_of_eventuallyEq α' 0 hev]
      by_cases hα' : α' = 0
      · have hα_single : α = Pi.single j 1 := by rw [hαeq, hα', zero_add]
        have hcond : (α = Pi.single k 1) ↔ k = j := by
          rw [hα_single]
          constructor
          · intro h
            have := congrFun h k
            by_cases hkj : k = j
            · exact hkj
            · simp [hkj] at this
          · rintro rfl; rfl
        rw [hα']
        simp only [wirt_zero]
        split_ifs <;> simp_all
      · have hpos : 1 ≤ midxAbs α' + midxAbs (0 : Fin n → ℕ) := by
          have : ∃ l : Fin n, α' l ≠ 0 := not_forall.mp fun h => hα' (funext h)
          obtain ⟨l, hl⟩ := this
          have hle : α' l ≤ midxAbs α' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          omega
        rw [wirt_const_of_pos _ hpos z]
        have hne : α ≠ Pi.single k 1 := by
          intro h
          have h1 : midxAbs α = 1 := by rw [h]; simp [midxAbs]
          have h2 : midxAbs α = midxAbs α' + 1 := by
            rw [hαeq]; simp [midxAbs, Finset.sum_add_distrib]
          have h3 : midxAbs α' = 0 := by omega
          apply hα'
          funext l
          have hle : α' l ≤ midxAbs α' :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
          have h0 : α' l = 0 := by omega
          exact h0
        rw [← hαeq, ite_eq_right_iff.mpr fun h => absurd h hne]
  · simp only [hβ, ↓reduceIte]
    rw [Catlin.Standard.Holomorphic.wirt_split α β (fun w : Cn n => w k)]
    have hev : wirt 0 β (fun w : Cn n => w k) =ᶠ[nhds z] (0 : Cn n → ℂ) :=
      Filter.Eventually.of_forall fun y =>
        Catlin.Standard.Holomorphic.wirt_zero_holomorphic isOpen_univ hhol hβ (Set.mem_univ y)
    rw [wirt_congr_of_eventuallyEq α 0 hev]
    exact wirt_zero_fn_all α 0 z

private theorem wirt_conj_coord_eq {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun w : Cn n => conj (w k)) z =
      if α = 0 then
        if β = 0 then conj (z k)
        else if β = Pi.single k 1 then 1 else 0
      else 0 := by
  have hcd : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  rw [wirt_conj_on α β hcd isOpen_univ (by simp) (Set.mem_univ z), wirt_coord_eq]
  split_ifs <;> simp

private theorem norm_wirt_two_re_le {n : ℕ} (k : Fin n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (α β : Fin n → ℕ) {z : Cn n} (hz : z ∈ closedPolydiscR n ρ) :
    ‖wirt α β (fun w : Cn n => 2 * ((w k).re : ℂ)) z‖ ≤ 2 * ρ := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) := funext fun w => by
    apply Complex.ext <;> (simp [Complex.ofReal_re, Complex.ofReal_im]; try ring)
  have hcd1 : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have hcd2 : ContDiffOn ℝ ∞ (fun w : Cn n => conj (w k)) Set.univ :=
    Complex.conjCLE.contDiff.comp_contDiffOn hcd1
  rw [heq, wirt_add_on α β hcd1 hcd2 isOpen_univ (by simp) (Set.mem_univ z)]
  have h1 : ‖wirt α β (fun w : Cn n => w k) z‖ ≤ ρ := by
    rw [wirt_coord_eq]
    split_ifs
    · exact hz k
    · simpa using hρ
    · simp; linarith
    · simp; linarith
  have h2 : ‖wirt α β (fun w : Cn n => conj (w k)) z‖ ≤ ρ := by
    rw [wirt_conj_coord_eq]
    split_ifs
    · simpa using hz k
    · simpa using hρ
    · simp; linarith
    · simp; linarith
  exact (norm_add_le _ _).trans (by linarith)

private theorem wirt_normSq_coord_eq {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) (z : Cn n) :
    wirt α β (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) z =
      wirt α 0 (fun w : Cn n => w k) z * wirt 0 β (fun w : Cn n => conj (w k)) z := by
  have heq : (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) =
      (fun w => w k) * (fun w => conj (w k)) := funext fun w => by
    have h := Complex.mul_conj (w k)
    rw [Complex.normSq_eq_norm_sq] at h
    simpa using h.symm
  have hcd1 : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have hcd2 : ContDiffOn ℝ ∞ (fun w : Cn n => conj (w k)) Set.univ :=
    Complex.conjCLE.contDiff.comp_contDiffOn hcd1
  rw [heq, wirt_mul_on α β hcd1 hcd2 isOpen_univ (by simp) (Set.mem_univ z)]
  rw [Finset.sum_eq_single α]
  · rw [Finset.sum_eq_single (0 : Fin n → ℕ)]
    · simp [midxChoose]
    · intro ν _ hν
      have h1 : wirt α ν (fun w : Cn n => w k) z = 0 := by
        rw [wirt_coord_eq]; simp [hν]
      simp [h1]
    · intro hmem; exact (hmem (Finset.mem_Iic.mpr (fun _ => Nat.zero_le _))).elim
  · intro μ hμ hμα
    refine Finset.sum_eq_zero fun ν _ => ?_
    have hle : μ ≤ α := Finset.mem_Iic.mp hμ
    have hsub : α - μ ≠ 0 := by
      intro h0
      apply hμα
      funext i
      have h1 := hle i
      have h2 : (α - μ) i = 0 := congrFun h0 i
      simp only [Pi.sub_apply, Nat.sub_eq_zero_iff_le] at h2
      exact le_antisymm h1 h2
    have h2 : wirt (α - μ) (β - ν) (fun w : Cn n => conj (w k)) z = 0 := by
      rw [wirt_conj_coord_eq]; simp [hsub]
    simp [h2]
  · intro hmem; exact (hmem (Finset.mem_Iic.mpr le_rfl)).elim

private theorem norm_wirt_normSq_coord_le {n : ℕ} (k : Fin n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (α β : Fin n → ℕ) {z : Cn n} (hz : z ∈ closedPolydiscR n ρ) :
    ‖wirt α β (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) z‖ ≤ ρ ^ 2 := by
  rw [wirt_normSq_coord_eq, norm_mul]
  have h1 : ‖wirt α 0 (fun w : Cn n => w k) z‖ ≤ ρ := by
    rw [wirt_coord_eq]
    split_ifs
    · exact hz k
    · simpa using hρ
    · simp; linarith
    · simp; linarith
  have h2 : ‖wirt 0 β (fun w : Cn n => conj (w k)) z‖ ≤ ρ := by
    rw [wirt_conj_coord_eq]
    split_ifs
    · simpa using hz k
    · simpa using hρ
    · simp; linarith
    · simp; linarith
  simpa [sq] using mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

private theorem wirt_r1_poly_quad_le {n p : ℕ} (hn : 0 < n) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (α β : Fin n → ℕ) {z : Cn n} (hz : z ∈ closedPolydiscR n ρ) :
    ‖wirt α β (fun w : Cn n =>
        2 * ((w ⟨0, hn⟩).re : ℂ) +
          ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) z‖ ≤
      2 * ρ + (n : ℝ) * ρ ^ 2 := by
  let f1 : Cn n → ℂ := fun w => 2 * ((w ⟨0, hn⟩).re : ℂ)
  let f2term : Fin n → Cn n → ℂ := fun k w =>
    if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0
  let f2 : Cn n → ℂ := fun w => ∑ k : Fin n, f2term k w
  have hf1_cd : ContDiffOn ℝ ∞ f1 Set.univ := by
    have heq : f1 = (fun w : Cn n => w ⟨0, hn⟩) + (fun w : Cn n => conj (w ⟨0, hn⟩)) :=
      funext fun w => by apply Complex.ext <;> (simp [f1, Complex.ofReal_re, Complex.ofReal_im]; try ring)
    rw [heq]
    exact (((EuclideanSpace.proj ⟨0, hn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
      (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj ⟨0, hn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
  have hf2term_cd : ∀ k : Fin n, ContDiffOn ℝ ∞ (f2term k) Set.univ := fun k => by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · have heq : f2term k = (fun w : Cn n => w k) * (fun w : Cn n => conj (w k)) :=
        funext fun w => by
          simp only [f2term, hk]
          have h := Complex.mul_conj (w k)
          rw [Complex.normSq_eq_norm_sq] at h
          simpa using h.symm
      rw [heq]
      exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.mul
        (Complex.conjCLE.contDiff.comp
          ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
    · have heq : f2term k = fun _ => 0 := funext fun w => by simp [f2term, hk]
      rw [heq]; exact contDiffOn_const
  have hf2_cd : ContDiffOn ℝ ∞ f2 Set.univ :=
    ContDiffOn.sum fun k _ => hf2term_cd k
  change ‖wirt α β (f1 + f2) z‖ ≤ _
  rw [wirt_add_on α β hf1_cd hf2_cd isOpen_univ (by simp) (Set.mem_univ z)]
  have h1 : ‖wirt α β f1 z‖ ≤ 2 * ρ := norm_wirt_two_re_le ⟨0, hn⟩ hρ α β hz
  have h2 : ‖wirt α β f2 z‖ ≤ (n : ℝ) * ρ ^ 2 := by
    change ‖wirt α β (fun w => ∑ k : Fin n, f2term k w) z‖ ≤ _
    rw [wirt_sum_on α β Finset.univ (fun k _ => hf2term_cd k) isOpen_univ (by simp) (Set.mem_univ z)]
    calc ‖∑ k : Fin n, wirt α β (f2term k) z‖
        ≤ ∑ k : Fin n, ‖wirt α β (f2term k) z‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, ρ ^ 2 := by
        refine Finset.sum_le_sum fun k _ => ?_
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
        · have heq : f2term k = fun w : Cn n => (‖w k‖ : ℂ) ^ 2 :=
            funext fun w => by simp [f2term, hk]
          rw [heq]
          exact norm_wirt_normSq_coord_le k hρ α β hz
        · have heq : f2term k = fun _ => 0 := funext fun w => by simp [f2term, hk]
          rw [heq, wirt_zero_fn_all, norm_zero]
          positivity
      _ = (n : ℝ) * ρ ^ 2 := by simp
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private theorem norm_wirt_rSys_le {n : ℕ} {S_pt : StandingData n} {K : ConstPackage}
    {R : ℝ} (_hR : 1 < R) {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {i : Fin n} (hi : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ))
    {ρ : ℝ} (hρ1 : 1 ≤ ρ) (hρR : ρ < R)
    (α β : Fin n → ℕ) {z : Cn n} (hz : z ∈ closedPolydiscR n ρ) :
    ‖wirt α β (cplx (sys.rSys i)) z‖ ≤
      K.B.C (midxAbs α + midxAbs β) + (n : ℝ) * ρ ^ 2 + 2 * ρ := by
  have hzR : z ∈ polydiscR n R := closedPolydiscR_subset_polydiscR_of_lt hρR hz
  rcases hi with hi0 | ⟨hip, hiμ⟩
  · have hi_eq : i = ⟨0, S_pt.n_pos⟩ := Fin.ext hi0
    subst hi_eq
    let qfn : Cn n → ℂ := fun w =>
      2 * ((w ⟨0, S_pt.n_pos⟩).re : ℂ) +
        ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0
    have hev : cplx (sys.rSys ⟨0, S_pt.n_pos⟩) =ᶠ[nhds z] qfn + cplx sys.R₁ := by
      filter_upwards [(isOpen_polydiscR R).mem_nhds hzR] with w hw
      change ((sys.rSys ⟨0, S_pt.n_pos⟩ w : ℝ) : ℂ) = qfn w + (sys.R₁ w : ℂ)
      rw [sys.cl_v_eq w hw]
      simp only [qfn]
      push_cast
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    have hq_cd : ContDiffOn ℝ ∞ qfn (polydiscR n R) := by
      have heq1 : (fun w : Cn n => 2 * ((w ⟨0, S_pt.n_pos⟩).re : ℂ)) =
          (fun w => w ⟨0, S_pt.n_pos⟩) + (fun w => conj (w ⟨0, S_pt.n_pos⟩)) :=
        funext fun w => by apply Complex.ext <;> (simp [Complex.ofReal_re, Complex.ofReal_im]; try ring)
      have h1 : ContDiffOn ℝ ∞ (fun w : Cn n => 2 * ((w ⟨0, S_pt.n_pos⟩).re : ℂ)) (polydiscR n R) := by
        rw [heq1]
        exact (((EuclideanSpace.proj ⟨0, S_pt.n_pos⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
          (Complex.conjCLE.contDiff.comp
            ((EuclideanSpace.proj ⟨0, S_pt.n_pos⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
      have h2 : ContDiffOn ℝ ∞ (fun w : Cn n =>
          ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) (polydiscR n R) := by
        refine ContDiffOn.sum fun k _ => ?_
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
        · have heq : (fun w : Cn n => if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) =
              (fun w : Cn n => w k) * (fun w : Cn n => conj (w k)) := funext fun w => by
            simp only [hk]
            have h := Complex.mul_conj (w k)
            rw [Complex.normSq_eq_norm_sq] at h
            simpa using h.symm
          rw [heq]
          exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.mul
            (Complex.conjCLE.contDiff.comp
              ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
        · have heq : (fun w : Cn n => if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) =
              fun _ => 0 := funext fun w => by simp [hk]
          rw [heq]; exact contDiffOn_const
      exact h1.add h2
    have hR1_cd : ContDiffOn ℝ ∞ (cplx sys.R₁) (polydiscR n R) := sys.cl_v_smooth.cplx
    rw [wirt_congr_of_eventuallyEq α β hev,
      wirt_add_on α β hq_cd hR1_cd (isOpen_polydiscR R) (by simp) hzR]
    have hq_le := wirt_r1_poly_quad_le (p := p) S_pt.n_pos hρ1 α β hz
    have hR1_le := sys.cl_v_d α β z hzR
    exact (norm_add_le _ _).trans (by linarith)
  · let qfn : Cn n → ℂ := fun w => 2 * ((w i).re : ℂ)
    have hev : cplx (sys.rSys i) =ᶠ[nhds z] qfn + cplx (sys.Rk i) := by
      filter_upwards [(isOpen_polydiscR R).mem_nhds hzR] with w hw
      change ((sys.rSys i w : ℝ) : ℂ) = qfn w + (sys.Rk i w : ℂ)
      rw [sys.cl_vi_eq i hip hiμ w hw]
      simp [qfn]
    have hq_cd : ContDiffOn ℝ ∞ qfn (polydiscR n R) := by
      have heq : qfn = (fun w : Cn n => w i) + (fun w : Cn n => conj (w i)) :=
        funext fun w => by apply Complex.ext <;> (simp [qfn, Complex.ofReal_re, Complex.ofReal_im]; try ring)
      rw [heq]
      exact (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
        (Complex.conjCLE.contDiff.comp
          ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
    have hRk_cd : ContDiffOn ℝ ∞ (cplx (sys.Rk i)) (polydiscR n R) :=
      (sys.cl_vi_smooth i hip hiμ).cplx
    rw [wirt_congr_of_eventuallyEq α β hev,
      wirt_add_on α β hq_cd hRk_cd (isOpen_polydiscR R) (by simp) hzR]
    have hq_le := norm_wirt_two_re_le i hρ1 α β hz
    have hRk_le := sys.cl_vi_c i hip hiμ α β z hzR
    have hnρ : 0 ≤ (n : ℝ) * ρ ^ 2 := by positivity
    exact (norm_add_le _ _).trans (by linarith)

private theorem wirt_comp_add_const {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U) (w₀ : Cn n)
    (α β : Fin n → ℕ) {z : Cn n} (hz : z + w₀ ∈ U) :
    wirt α β (g ∘ fun u => u + w₀) z = wirt α β g (z + w₀) := by
  let τ : Cn n → Cn n := fun u => u + w₀
  let V : Set (Cn n) := τ ⁻¹' U
  have hτ_diff : Differentiable ℂ τ := differentiable_id.add_const w₀
  have hV : IsOpen V := hU.preimage hτ_diff.continuous
  have hzV : z ∈ V := hz
  have hMaps : Set.MapsTo τ V U := fun _ hy => hy
  have hτ_cd : ContDiffOn ℝ ∞ τ V :=
    (hτ_diff.differentiableOn.contDiffOn_real isOpen_univ le_rfl).mono (Set.subset_univ V)
  have hgτ_cd : ContDiffOn ℝ ∞ (g ∘ τ) V := hg.comp hτ_cd hMaps
  -- Proof by induction on `midxAbs α + midxAbs β`
  have key : ∀ (m : ℕ) (α β : Fin n → ℕ), midxAbs α + midxAbs β = m →
      ∀ x ∈ V, wirt α β (g ∘ τ) x = wirt α β g (x + w₀) := by
    intro m
    induction m with
    | zero =>
      intro α β hm x _
      have hαabs : midxAbs α = 0 := by omega
      have hβabs : midxAbs β = 0 := by omega
      have hα0 : α = 0 := funext fun j => by
        have hle : α j ≤ midxAbs α :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have h0 : α j = 0 := by omega
        exact h0
      have hβ0 : β = 0 := funext fun j => by
        have hle : β j ≤ midxAbs β :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        have h0 : β j = 0 := by omega
        exact h0
      subst hα0; subst hβ0
      simp [τ]
    | succ m ih =>
      intro α β hm x hx
      by_cases hα : α ≠ 0
      · have hex : ∃ j : Fin n, α j ≠ 0 := not_forall.mp fun h => hα (funext h)
        obtain ⟨j, hj⟩ := hex
        let α' : Fin n → ℕ := fun i => if i = j then α i - 1 else α i
        have hαeq : α = α' + Pi.single j 1 := by
          funext i
          by_cases hij : i = j
          · subst hij; simp only [α', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
          · simp [α', hij]
        have hm' : midxAbs α' + midxAbs β = m := by
          have hs : midxAbs α = midxAbs α' + 1 := by
            rw [hαeq]; simp [midxAbs, Finset.sum_add_distrib]
          omega
        have hev : wirt α' β (g ∘ τ) =ᶠ[nhds x] (fun y => wirt α' β g (τ y)) := by
          filter_upwards [hV.mem_nhds hx] with y hy
          exact ih α' β hm' y hy
        have hdz_eq : dz j (wirt α' β (g ∘ τ)) x = dz j (fun y => wirt α' β g (τ y)) x :=
          dz_congr_of_eventuallyEq hev j
        rw [hαeq, ← dz_wirt_on j α' β hgτ_cd hV (by simp) hx, hdz_eq]
        have hgw_cd : ContDiffOn ℝ ∞ (wirt α' β g) U :=
          Catlin.Standard.Calculus.wirt_contDiffOn_top hg hU
        have hgw_at : DifferentiableAt ℝ (wirt α' β g) (τ x) :=
          (hgw_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
        change dz j (wirt α' β g ∘ τ) x = wirt (α' + Pi.single j 1) β g (τ x)
        rw [dz_comp_holomorphic hgw_at (hτ_diff x) j]
        have hdzτ : ∀ k : Fin n, dz j (fun y => τ y k) x = if k = j then 1 else 0 := fun k => by
          have h1 : dz j ((fun y : Cn n => y k) + (fun _ => w₀ k)) x =
              dz j (fun y : Cn n => y k) x + dz j (fun _ : Cn n => w₀ k) x :=
            dz_add j ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt.restrictScalars ℝ)
              (differentiableAt_const (w₀ k))
          change dz j ((fun y : Cn n => y k) + (fun _ => w₀ k)) x = _
          rw [h1, dz_coord, dz_const, add_zero]
        rw [Finset.sum_eq_single j]
        · simp only [hdzτ j, ↓reduceIte, mul_one]
          exact dz_wirt_on j α' β hg hU (by simp) hx
        · intro k _ hkj
          simp [hdzτ k, hkj]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
      · push Not at hα
        have hβ : β ≠ 0 := by
          intro hβ0
          simp [hα, hβ0] at hm
        have hex : ∃ j : Fin n, β j ≠ 0 := not_forall.mp fun h => hβ (funext h)
        obtain ⟨j, hj⟩ := hex
        let β' : Fin n → ℕ := fun i => if i = j then β i - 1 else β i
        have hβeq : β = β' + Pi.single j 1 := by
          funext i
          by_cases hij : i = j
          · subst hij; simp only [β', Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
          · simp [β', hij]
        have hm' : midxAbs α + midxAbs β' = m := by
          have hs : midxAbs β = midxAbs β' + 1 := by
            rw [hβeq]; simp [midxAbs, Finset.sum_add_distrib]
          omega
        have hev : wirt α β' (g ∘ τ) =ᶠ[nhds x] (fun y => wirt α β' g (τ y)) := by
          filter_upwards [hV.mem_nhds hx] with y hy
          exact ih α β' hm' y hy
        have hdzbar_eq : dzbar j (wirt α β' (g ∘ τ)) x = dzbar j (fun y => wirt α β' g (τ y)) x :=
          dzbar_congr_of_eventuallyEq hev j
        rw [hβeq, ← dzbar_wirt_on j α β' hgτ_cd hV (by simp) hx, hdzbar_eq]
        have hgw_cd : ContDiffOn ℝ ∞ (wirt α β' g) U :=
          Catlin.Standard.Calculus.wirt_contDiffOn_top hg hU
        have hgw_at : DifferentiableAt ℝ (wirt α β' g) (τ x) :=
          (hgw_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
        change dzbar j (wirt α β' g ∘ τ) x = wirt α (β' + Pi.single j 1) g (τ x)
        rw [dzbar_comp_holomorphic hgw_at (hτ_diff x) j]
        have hdzτ : ∀ k : Fin n, dz j (fun y => τ y k) x = if k = j then 1 else 0 := fun k => by
          have h1 : dz j ((fun y : Cn n => y k) + (fun _ => w₀ k)) x =
              dz j (fun y : Cn n => y k) x + dz j (fun _ : Cn n => w₀ k) x :=
            dz_add j ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiableAt.restrictScalars ℝ)
              (differentiableAt_const (w₀ k))
          change dz j ((fun y : Cn n => y k) + (fun _ => w₀ k)) x = _
          rw [h1, dz_coord, dz_const, add_zero]
        rw [Finset.sum_eq_single j]
        · simp only [hdzτ j, ↓reduceIte, map_one, mul_one]
          exact dzbar_wirt_on j α β' hg hU (by simp) hx
        · intro k _ hkj
          simp [hdzτ k, hkj]
        · intro hmem; exact (hmem (Finset.mem_univ j)).elim
  exact key (midxAbs α + midxAbs β) α β rfl z hzV

private theorem norm_sub_zero_of_wirt_le_on_closedPolydisc {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) (hsub : closedPolydiscR n 1 ⊆ U)
    {g : Cn n → ℂ} (hg : ContDiffOn ℝ ∞ g U)
    {M : ℝ} (hM : 0 ≤ M)
    (hdz : ∀ j : Fin n, ∀ z ∈ closedPolydiscR n 1, ‖dz j g z‖ ≤ M)
    (hdzbar : ∀ j : Fin n, ∀ z ∈ closedPolydiscR n 1, ‖dzbar j g z‖ ≤ M)
    {w₀ : Cn n} (hw₀ : w₀ ∈ closedPolydiscR n 1) :
    ‖g w₀ - g 0‖ ≤ 2 * (n : ℝ) * M * supNorm w₀ := by
  have h0 : (0 : Cn n) ∈ closedPolydiscR n 1 := zero_mem_closedPolydiscR zero_le_one
  have hconv : Convex ℝ (closedPolydiscR n 1) := convex_closedPolydiscR 1
  have hhas : ∀ x ∈ closedPolydiscR n 1,
      HasFDerivWithinAt g (fderiv ℝ g x) (closedPolydiscR n 1) x := by
    intro x hx
    exact ((hg.contDiffAt (hU.mem_nhds (hsub hx))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hbound : ∀ x ∈ closedPolydiscR n 1, ‖fderiv ℝ g x‖ ≤ 2 * Real.sqrt n * M := by
    intro x hx
    exact Catlin.Standard.Calculus.MeanValue.norm_fderiv_real_complex_le_of_wirtinger_le
      (fun j => hdz j x hx) (fun j => hdzbar j x hx)
  have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hhas hbound h0 hw₀
  rw [sub_zero] at hmv
  have hnorm : ‖w₀‖ ≤ Real.sqrt n * supNorm w₀ := norm_le_sqrt_mul_supNorm w₀
  calc ‖g w₀ - g 0‖
      ≤ 2 * Real.sqrt n * M * ‖w₀‖ := hmv
    _ ≤ 2 * Real.sqrt n * M * (Real.sqrt n * supNorm w₀) :=
        mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 2 * (Real.sqrt n * Real.sqrt n) * M * supNorm w₀ := by ring
    _ = 2 * (n : ℝ) * M * supNorm w₀ := by rw [Real.mul_self_sqrt (Nat.cast_nonneg n)]

private theorem norm_wirt_hol_cauchy {n T m : ℕ} {G : Cn n → Cn n}
    (hG_diff : Differentiable ℂ G)
    (hG_bd : CTnorm T (closedPolydiscR n 4) (G - _root_.id) ≤ 1)
    {x : Cn n} (hx : x ∈ closedPolydiscR n 3)
    (r : Fin n) (μ : Fin n → ℕ) (hμ : midxAbs μ ≤ m + 1) :
    ‖wirt μ 0 (fun y => G y r) x‖ ≤ renMhol m := by
  let ρ : Fin n → ℝ := fun _ => (1 : ℝ)
  have hρ : ∀ k : Fin n, 0 < ρ k := fun _ => zero_lt_one
  have hsub : Catlin.openPolydisc x ρ ⊆ closedPolydiscR n 4 := by
    intro y hy k
    have hyk : ‖y k - x k‖ < 1 := hy k
    have hxk : ‖x k‖ ≤ 3 := hx k
    have htri : ‖y k‖ ≤ ‖y k - x k‖ + ‖x k‖ := by
      have := norm_add_le (y k - x k) (x k)
      rwa [sub_add_cancel] at this
    linarith
  have hA : ∀ y ∈ Catlin.openPolydisc x ρ, ‖G y r‖ ≤ 5 := by
    intro y hy
    have hy4 : y ∈ closedPolydiscR n 4 := hsub hy
    have hsup : supNorm (G y - y) ≤ CTnorm T (closedPolydiscR n 4) (G - _root_.id) :=
      (supNorm_sub_id_le_CTnorm_closedPolydiscR T hG_diff.continuous hy4).1
    have hsub_r : ‖G y r - y r‖ ≤ supNorm (G y - y) :=
      Catlin.Cited.norm_coord_le_cnSupNorm (G y - y) r
    have hyr : ‖y r‖ ≤ 4 := hy4 r
    have htri : ‖G y r‖ ≤ ‖G y r - y r‖ + ‖y r‖ := by
      have := norm_add_le (G y r - y r) (y r)
      rwa [sub_add_cancel] at this
    linarith
  have hcauchy := Catlin.norm_wirt_le_of_openPolydisc hρ
    (((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).differentiable.comp hG_diff).differentiableOn) hA μ
  have hprod : (∏ k : Fin n, ρ k ^ (μ k)) = 1 := by simp [ρ]
  rw [hprod, div_one] at hcauchy
  have hfac : (midxFact μ : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast (midxFact_le_factorial_midxAbs μ).trans (Nat.factorial_le hμ)
  unfold renMhol
  calc ‖wirt μ 0 (fun y => G y r) x‖ ≤ (midxFact μ : ℝ) * 5 := hcauchy
    _ ≤ ((m + 1).factorial : ℝ) * 5 := by nlinarith

private theorem norm_list_prod_le {M : ℝ} (hM : 0 ≤ M) :
    ∀ (xs : _root_.List ℂ), (∀ x ∈ xs, ‖x‖ ≤ M) → ‖xs.prod‖ ≤ M ^ xs.length
  | [], _ => by simp
  | x :: xs, h => by
    rw [_root_.List.prod_cons, _root_.List.length_cons, pow_succ', norm_mul]
    have hx : ‖x‖ ≤ M := h x (by simp)
    have hxs : ‖xs.prod‖ ≤ M ^ xs.length :=
      norm_list_prod_le hM xs fun y hy => h y (by simp [hy])
    exact mul_le_mul hx hxs (norm_nonneg _) hM

private theorem norm_list_prod_sub_le :
    ∀ (xs ys : _root_.List ℂ), xs.length = ys.length →
      ∀ {M δ : ℝ}, 0 ≤ M → 0 ≤ δ →
        (∀ x ∈ xs, ‖x‖ ≤ M) →
        (∀ y ∈ ys, ‖y‖ ≤ M) →
        (∀ (i : ℕ) (hx : i < xs.length) (hy : i < ys.length), ‖xs[i] - ys[i]‖ ≤ δ) →
        ‖xs.prod - ys.prod‖ ≤ (xs.length : ℝ) * M ^ (xs.length - 1) * δ
  | [], [], _, M, δ, hM, hδ, _, _, _ => by simp
  | _ :: _, [], hlen, _, _, _, _, _, _, _ => by simp at hlen
  | [], _ :: _, hlen, _, _, _, _, _, _, _ => by simp at hlen
  | x :: xs, y :: ys, hlen, M, δ, hM, hδ, hxs, hys, hdiff => by
    have hlen' : xs.length = ys.length := by simpa using hlen
    have hx_le : ‖x‖ ≤ M := hxs x (by simp)
    have hy_le : ‖y‖ ≤ M := hys y (by simp)
    have hxs_sub : ∀ a ∈ xs, ‖a‖ ≤ M := fun a ha => hxs a (by simp [ha])
    have hys_sub : ∀ b ∈ ys, ‖b‖ ≤ M := fun b hb => hys b (by simp [hb])
    have hdiff0 : ‖x - y‖ ≤ δ := hdiff 0 (by simp) (by simp)
    have hdiff_tail : ∀ (i : ℕ) (hx : i < xs.length) (hy : i < ys.length), ‖xs[i] - ys[i]‖ ≤ δ :=
      fun i hx hy => hdiff (i + 1) (Nat.succ_lt_succ hx) (Nat.succ_lt_succ hy)
    have ih := norm_list_prod_sub_le xs ys hlen' hM hδ hxs_sub hys_sub hdiff_tail
    have hxs_prod : ‖xs.prod‖ ≤ M ^ xs.length := norm_list_prod_le hM xs hxs_sub
    have hsplit : (x :: xs).prod - (y :: ys).prod =
        (x - y) * xs.prod + y * (xs.prod - ys.prod) := by
      simp only [_root_.List.prod_cons]; ring
    rw [hsplit, _root_.List.length_cons, Nat.add_sub_cancel]
    have hterm1 : ‖(x - y) * xs.prod‖ ≤ M ^ xs.length * δ := by
      rw [norm_mul, mul_comm]
      exact mul_le_mul hxs_prod hdiff0 (norm_nonneg _) (pow_nonneg hM _)
    have hterm2 : ‖y * (xs.prod - ys.prod)‖ ≤ (xs.length : ℝ) * M ^ xs.length * δ := by
      rw [norm_mul]
      rcases Nat.eq_zero_or_pos xs.length with hl0 | hlpos
      · have hxs0 : xs = [] := _root_.List.eq_nil_of_length_eq_zero hl0
        have hys0 : ys = [] := _root_.List.eq_nil_of_length_eq_zero (hl0 ▸ hlen'.symm)
        subst hxs0; subst hys0
        simp
      · have hpow : M * M ^ (xs.length - 1) = M ^ xs.length := by
          conv_rhs => rw [← Nat.sub_add_cancel hlpos, pow_succ']
        calc ‖y‖ * ‖xs.prod - ys.prod‖
            ≤ M * ((xs.length : ℝ) * M ^ (xs.length - 1) * δ) :=
              mul_le_mul hy_le ih (norm_nonneg _) hM
          _ = (xs.length : ℝ) * (M * M ^ (xs.length - 1)) * δ := by ring
          _ = (xs.length : ℝ) * M ^ xs.length * δ := by rw [hpow]
    calc ‖(x - y) * xs.prod + y * (xs.prod - ys.prod)‖
        ≤ ‖(x - y) * xs.prod‖ + ‖y * (xs.prod - ys.prod)‖ := norm_add_le _ _
      _ ≤ M ^ xs.length * δ + (xs.length : ℝ) * M ^ xs.length * δ := add_le_add hterm1 hterm2
      _ = ((xs.length + 1 : ℕ) : ℝ) * M ^ xs.length * δ := by push_cast; ring

private theorem norm_wirt_comp_sub_zero {n T : ℕ} {H : Cn n → Cn n}
    (hH_diff : Differentiable ℂ H) (hH0 : H 0 = 0)
    {B η : ℝ} (hB : 0 ≤ B) (hη : 0 ≤ η) (hBη : B * η ≤ 1)
    (hH_bd : CTnorm T (closedPolydiscR n 4) (H - _root_.id) ≤ B * η)
    {f : Cn n → ℝ} (hf_cd : ContDiffAt ℝ (T : ℕ) f 0)
    {Mf : ℝ} (hMf0 : 0 ≤ Mf)
    (hMf : ∀ α' β' : Fin n → ℕ, midxAbs α' + midxAbs β' ≤ T →
      ‖wirt α' β' (cplx f) 0‖ ≤ Mf)
    {α β : Fin n → ℕ} (hαβ : midxAbs α + midxAbs β ≤ T) :
    ‖wirt α β (cplx (f ∘ H)) 0 - wirt α β (cplx f) 0‖ ≤
      (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * Mf * (T : ℝ) * (2 : ℝ) ^ T * (B * η) := by
  have hfc_cd : ContDiffAt ℝ (T : ℕ) (cplx f) 0 :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp 0 hf_cd
  have hcomp_H : cplx (f ∘ H) = cplx f ∘ H := rfl
  have hid_eq : wirt α β (cplx f) 0 =
      ∑ t ∈ Catlin.Standard.Holomorphic.faaTerms n n α β,
        (t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 *
          t.holProd (_root_.id : Cn n → Cn n) 0 * t.antiProd (_root_.id : Cn n → Cn n) 0 := by
    have hcomp_id : cplx f = cplx f ∘ (_root_.id : Cn n → Cn n) := rfl
    conv_lhs => rw [hcomp_id]
    exact Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
      differentiable_id.differentiableOn rfl hfc_cd hαβ
  rw [hcomp_H, Catlin.Cited.faaDiBruno_contDiffAt_zero isOpen_univ (Set.mem_univ 0)
      hH_diff.differentiableOn hH0 hfc_cd hαβ,
    hid_eq, ← Finset.sum_sub_distrib]
  have hsum_le :
      ‖∑ t ∈ Catlin.Standard.Holomorphic.faaTerms n n α β,
          ((t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 * t.holProd H 0 * t.antiProd H 0 -
           (t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 * t.holProd _root_.id 0 * t.antiProd _root_.id 0)‖ ≤
        ∑ _t ∈ Catlin.Standard.Holomorphic.faaTerms n n α β,
          (Catlin.Cited.faaDiBrunoBound n T : ℝ) * Mf * (T : ℝ) * (2 : ℝ) ^ T * (B * η) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => ?_)
    have hcoeff : (t.coeff : ℝ) ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
      exact_mod_cast Catlin.Standard.Holomorphic.faaTerms_coeff_le hαβ ht
    have hα_le : midxAbs t.α ≤ midxAbs α := (Catlin.Standard.Holomorphic.faaTerms_midxAbs_α ht).1
    have hβ_le : midxAbs t.β ≤ midxAbs β := (Catlin.Standard.Holomorphic.faaTerms_midxAbs_β ht).1
    have ht_ord : midxAbs t.α + midxAbs t.β ≤ T := (Nat.add_le_add hα_le hβ_le).trans hαβ
    have hf_bd : ‖wirt t.α t.β (cplx f) 0‖ ≤ Mf := hMf t.α t.β ht_ord
    have hfactor : (t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 * t.holProd H 0 * t.antiProd H 0 -
        (t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 * t.holProd _root_.id 0 * t.antiProd _root_.id 0 =
        ((t.coeff : ℂ) * wirt t.α t.β (cplx f) 0) *
          (t.holProd H 0 * t.antiProd H 0 - t.holProd _root_.id 0 * t.antiProd _root_.id 0) := by
      ring
    rw [hfactor, norm_mul, norm_mul, Complex.norm_natCast]
    have hhol_sum := Catlin.Standard.Holomorphic.faaTerms_holBlocks_sum ht
    have hanti_sum := Catlin.Standard.Holomorphic.faaTerms_antiBlocks_sum ht
    have hmem_sum : ∀ (M : _root_.List (Fin n → ℕ)) (μ : Fin n → ℕ),
        μ ∈ M → ∀ i : Fin n, μ i ≤ M.sum i := by
      intro M μ hμ i
      induction M with
      | nil => simp at hμ
      | cons a as ihM =>
        simp only [_root_.List.mem_cons, _root_.List.sum_cons, Pi.add_apply] at hμ ⊢
        rcases hμ with rfl | hμ'
        · exact Nat.le_add_right _ _
        · exact (ihM hμ').trans (Nat.le_add_left _ _)
    have hblock_le_T : ∀ {L : _root_.List ((Fin n → ℕ) × Fin n)} {S : Fin n → ℕ},
        (L.map Prod.fst).sum = S → midxAbs S ≤ T → ∀ b ∈ L, midxAbs b.1 ≤ T := by
      intro L S hsum hST b hb
      have hmem : b.1 ∈ L.map Prod.fst := _root_.List.mem_map.mpr ⟨b, hb, rfl⟩
      have hsum_le : midxAbs b.1 ≤ midxAbs S := by
        rw [← hsum]
        exact Finset.sum_le_sum fun i _ => hmem_sum (L.map Prod.fst) b.1 hmem i
      exact hsum_le.trans hST
    have hhol_le_T : ∀ b ∈ t.holBlocks, midxAbs b.1 ≤ T :=
      hblock_le_T hhol_sum (Nat.le_trans (Nat.le_add_right _ _) hαβ)
    have hanti_le_T : ∀ c ∈ t.antiBlocks, midxAbs c.1 ≤ T :=
      hblock_le_T hanti_sum (Nat.le_trans (Nat.le_add_left _ _) hαβ)
    let blkList : _root_.List (((Fin n → ℕ) × Fin n) × Bool) :=
      t.holBlocks.map (fun b => (b, false)) ++ t.antiBlocks.map (fun c => (c, true))
    let evalBlk : (Cn n → Cn n) → (((Fin n → ℕ) × Fin n) × Bool) → ℂ := fun G p =>
      if p.2 then conj (wirt p.1.1 0 (fun y => G y p.1.2) 0) else wirt p.1.1 0 (fun y => G y p.1.2) 0
    have hblk_mem_le_T : ∀ p ∈ blkList, midxAbs p.1.1 ≤ T := by
      intro p hp
      rw [_root_.List.mem_append, _root_.List.mem_map, _root_.List.mem_map] at hp
      rcases hp with ⟨b, hb, rfl⟩ | ⟨c, hc, rfl⟩
      · exact hhol_le_T b hb
      · exact hanti_le_T c hc
    have hprodH : (blkList.map (evalBlk H)).prod = t.holProd H 0 * t.antiProd H 0 := by
      simp [blkList, evalBlk, _root_.List.map_append, _root_.List.prod_append,
        _root_.List.map_map, Function.comp_def,
        Catlin.Standard.Holomorphic.FaaDiBrunoTerm.holProd,
        Catlin.Standard.Holomorphic.FaaDiBrunoTerm.antiProd,
        Catlin.Standard.Holomorphic.prodK, Catlin.Standard.Holomorphic.antiProdK]
    have hprodId : (blkList.map (evalBlk _root_.id)).prod =
        t.holProd _root_.id 0 * t.antiProd _root_.id 0 := by
      simp [blkList, evalBlk, _root_.List.map_append, _root_.List.prod_append,
        _root_.List.map_map, Function.comp_def,
        Catlin.Standard.Holomorphic.FaaDiBrunoTerm.holProd,
        Catlin.Standard.Holomorphic.FaaDiBrunoTerm.antiProd,
        Catlin.Standard.Holomorphic.prodK, Catlin.Standard.Holomorphic.antiProdK]
    have hlen_blk : blkList.length ≤ T := by
      have hlen_eq : blkList.length = midxAbs t.α + midxAbs t.β := by
        simp [blkList, _root_.List.length_append, t.midxAbs_α, t.midxAbs_β]
      exact hlen_eq ▸ ht_ord
    have hdiff_blk : ∀ p ∈ blkList, ‖evalBlk H p - evalBlk _root_.id p‖ ≤ B * η := by
      intro p hp
      have hpT := hblk_mem_le_T p hp
      have h04 : (0 : Cn n) ∈ closedPolydiscR n 4 := zero_mem_closedPolydiscR (by norm_num)
      have hH_sub_diff : Differentiable ℂ (H - (_root_.id : Cn n → Cn n)) :=
        hH_diff.sub differentiable_id
      have hsub_le : ‖wirt p.1.1 0 (fun y => H y p.1.2 - y p.1.2) 0‖ ≤ B * η := by
        have h1 := norm_wirt_le_CTnorm (isCompact_closedPolydiscR 4) hH_sub_diff (i := p.1.2) hpT h04
        exact h1.trans hH_bd
      have hcd1 : ContDiffOn ℝ ∞ (fun y : Cn n => H y p.1.2 - y p.1.2) Set.univ :=
        ((EuclideanSpace.proj p.1.2 : Cn n →L[ℂ] ℂ).differentiable.comp
          hH_sub_diff).differentiableOn.contDiffOn_real isOpen_univ le_rfl
      have hcd2 : ContDiffOn ℝ ∞ (fun y : Cn n => y p.1.2) Set.univ :=
        ((EuclideanSpace.proj p.1.2 : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
      have hsum_fn : (fun y : Cn n => H y p.1.2) =
          (fun y => H y p.1.2 - y p.1.2) + (fun y => y p.1.2) := funext fun y => by
        simp [sub_add_cancel]
      have hdiff_w : wirt p.1.1 0 (fun y => H y p.1.2) 0 - wirt p.1.1 0 (fun y => y p.1.2) 0 =
          wirt p.1.1 0 (fun y => H y p.1.2 - y p.1.2) 0 := by
        rw [hsum_fn, wirt_add_on p.1.1 0 hcd1 hcd2 isOpen_univ (by simp) (Set.mem_univ 0),
          add_sub_cancel_right]
      cases hpb : p.2
      · simp only [evalBlk, hpb, Bool.false_eq_true, ↓reduceIte]
        change ‖wirt p.1.1 0 (fun y => H y p.1.2) 0 - wirt p.1.1 0 (fun y => y p.1.2) 0‖ ≤ B * η
        rw [hdiff_w]
        exact hsub_le
      · simp only [evalBlk, hpb, ↓reduceIte, ← map_sub, Complex.norm_conj]
        change ‖wirt p.1.1 0 (fun y => H y p.1.2) 0 - wirt p.1.1 0 (fun y => y p.1.2) 0‖ ≤ B * η
        rw [hdiff_w]
        exact hsub_le
    have hid_le : ∀ p ∈ blkList, ‖evalBlk _root_.id p‖ ≤ 2 := by
      intro p _
      have hid1 : ‖wirt p.1.1 0 (fun y : Cn n => y p.1.2) 0‖ ≤ 1 := by
        rw [wirt_coord_eq]
        split_ifs <;> simp
      cases hpb : p.2
      · simp only [evalBlk, hpb, Bool.false_eq_true, ↓reduceIte]
        change ‖wirt p.1.1 0 (fun y : Cn n => y p.1.2) 0‖ ≤ 2
        exact hid1.trans (by norm_num)
      · simp only [evalBlk, hpb, ↓reduceIte, Complex.norm_conj]
        change ‖wirt p.1.1 0 (fun y : Cn n => y p.1.2) 0‖ ≤ 2
        exact hid1.trans (by norm_num)
    have hH_le : ∀ p ∈ blkList, ‖evalBlk H p‖ ≤ 2 := by
      intro p hp
      have hd := hdiff_blk p hp
      have hid1 : ‖evalBlk _root_.id p‖ ≤ 1 := by
        have h1 : ‖wirt p.1.1 0 (fun y : Cn n => y p.1.2) 0‖ ≤ 1 := by
          rw [wirt_coord_eq]
          split_ifs <;> simp
        cases hpb : p.2
        · simp only [evalBlk, hpb, Bool.false_eq_true, ↓reduceIte]
          exact h1
        · simp only [evalBlk, hpb, ↓reduceIte, Complex.norm_conj]
          exact h1
      have htri : ‖evalBlk H p‖ ≤ ‖evalBlk H p - evalBlk _root_.id p‖ + ‖evalBlk _root_.id p‖ := by
        have := norm_add_le (evalBlk H p - evalBlk _root_.id p) (evalBlk _root_.id p)
        rwa [sub_add_cancel] at this
      exact htri.trans (by linarith)
    have hprod_diff : ‖t.holProd H 0 * t.antiProd H 0 - t.holProd _root_.id 0 * t.antiProd _root_.id 0‖ ≤
        (T : ℝ) * (2 : ℝ) ^ T * (B * η) := by
      rw [← hprodH, ← hprodId]
      have hlist := norm_list_prod_sub_le (blkList.map (evalBlk H)) (blkList.map (evalBlk _root_.id))
        (by simp) (by norm_num : (0 : ℝ) ≤ 2) (mul_nonneg hB hη)
        (fun x hx => by
          rw [_root_.List.mem_map] at hx
          rcases hx with ⟨p, hp, rfl⟩
          exact hH_le p hp)
        (fun y hy => by
          rw [_root_.List.mem_map] at hy
          rcases hy with ⟨p, hp, rfl⟩
          exact hid_le p hp)
        (fun i hx hy => by
          rw [_root_.List.getElem_map, _root_.List.getElem_map]
          have hi : i < blkList.length := by simpa using hx
          exact hdiff_blk blkList[i] (_root_.List.getElem_mem hi))
      simp only [_root_.List.length_map] at hlist
      have hlen_real : (blkList.length : ℝ) ≤ (T : ℝ) := by exact_mod_cast hlen_blk
      have hpow_le : (2 : ℝ) ^ (blkList.length - 1) ≤ (2 : ℝ) ^ T :=
        pow_le_pow_right₀ (by norm_num) ((Nat.sub_le blkList.length 1).trans hlen_blk)
      calc ‖(blkList.map (evalBlk H)).prod - (blkList.map (evalBlk _root_.id)).prod‖
          ≤ (blkList.length : ℝ) * (2 : ℝ) ^ (blkList.length - 1) * (B * η) := hlist
        _ ≤ (T : ℝ) * (2 : ℝ) ^ T * (B * η) := by gcongr
    have hmul_le : (t.coeff : ℝ) * ‖wirt t.α t.β (cplx f) 0‖ *
        ‖t.holProd H 0 * t.antiProd H 0 - t.holProd _root_.id 0 * t.antiProd _root_.id 0‖ ≤
        (Catlin.Cited.faaDiBrunoBound n T : ℝ) * Mf * (T : ℝ) * (2 : ℝ) ^ T * (B * η) := by
      have hc1 : (t.coeff : ℝ) * ‖wirt t.α t.β (cplx f) 0‖ ≤
          (Catlin.Cited.faaDiBrunoBound n T : ℝ) * Mf :=
        mul_le_mul hcoeff hf_bd (norm_nonneg _) (by positivity)
      calc (t.coeff : ℝ) * ‖wirt t.α t.β (cplx f) 0‖ *
            ‖t.holProd H 0 * t.antiProd H 0 - t.holProd _root_.id 0 * t.antiProd _root_.id 0‖
          ≤ ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * Mf) * ((T : ℝ) * (2 : ℝ) ^ T * (B * η)) :=
            mul_le_mul hc1 hprod_diff (norm_nonneg _) (by positivity)
        _ = (Catlin.Cited.faaDiBrunoBound n T : ℝ) * Mf * (T : ℝ) * (2 : ℝ) ^ T * (B * η) := by ring
    exact hmul_le
  have hcard : ((Catlin.Standard.Holomorphic.faaTerms n n α β).card : ℝ) ≤
      (Catlin.Cited.faaDiBrunoBound n T : ℝ) := by
    exact_mod_cast Catlin.Standard.Holomorphic.faaTerms_card_le hαβ
  calc ‖∑ t ∈ Catlin.Standard.Holomorphic.faaTerms n n α β,
        ((t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 * t.holProd H 0 * t.antiProd H 0 -
         (t.coeff : ℂ) * wirt t.α t.β (cplx f) 0 * t.holProd _root_.id 0 * t.antiProd _root_.id 0)‖
      ≤ ∑ _t ∈ Catlin.Standard.Holomorphic.faaTerms n n α β,
          (Catlin.Cited.faaDiBrunoBound n T : ℝ) * Mf * (T : ℝ) * (2 : ℝ) ^ T * (B * η) := hsum_le
    _ = ((Catlin.Standard.Holomorphic.faaTerms n n α β).card : ℝ) *
          ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * Mf * (T : ℝ) * (2 : ℝ) ^ T * (B * η)) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Catlin.Cited.faaDiBrunoBound n T : ℝ) *
          ((Catlin.Cited.faaDiBrunoBound n T : ℝ) * Mf * (T : ℝ) * (2 : ℝ) ^ T * (B * η)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * Mf * (T : ℝ) * (2 : ℝ) ^ T * (B * η) := by ring

private theorem fullCTnormScalar_zero_le {n T : ℕ} {g : Cn n → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T → ‖wirt α β g 0‖ ≤ M) :
    fullCTnormScalar T ({(0 : Cn n)} : Set (Cn n)) g ≤ M := by
  unfold fullCTnormScalar
  rw [← NNReal.coe_mk M hM, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro p hp
  rw [Catlin.Standard.Calculus.mem_biMidxLe] at hp
  rw [Set.image_singleton, csSup_singleton, Real.toNNReal_le_iff_le_coe]
  exact hg p.1 p.2 hp

private theorem fullCTnormScalar_comp_le {n T : ℕ} (K : ConstPackage)
    {f : Cn n → ℝ} {U₀ : Set (Cn n)} (hU₀ : IsOpen U₀) (h0U₀ : (0 : Cn n) ∈ U₀)
    (hf_cd : ContDiffOn ℝ ∞ (cplx f) U₀)
    (hf_bd : ∀ α β : Fin n → ℕ, midxAbs α + midxAbs β ≤ T + 1 → ‖wirt α β (cplx f) 0‖ ≤ renMr n T K)
    {H : Cn n → Cn n} (hH_diff : Differentiable ℂ H) (hH0 : H 0 = 0)
    (hH_bd : CTnorm T (closedPolydiscR n 4) (H - _root_.id) ≤ 1) :
    fullCTnormScalar (T + 1) ({(0 : Cn n)} : Set (Cn n)) (cplx (f ∘ H)) ≤ renMunif n T K := by
  refine fullCTnormScalar_zero_le (renMunif_pos n T K).le fun α β hαβ => ?_
  let V : Set (Cn n) := H ⁻¹' U₀
  have hV : IsOpen V := hU₀.preimage hH_diff.continuous
  have h0V : (0 : Cn n) ∈ V := by simp [V, hH0, h0U₀]
  have hMaps : Set.MapsTo H V U₀ := fun _ hy => hy
  have hMr0 : 0 ≤ renMr n T K := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_renMr n T K)
  have hMf : ∀ α' β' : Fin n → ℕ, midxAbs α' + midxAbs β' ≤ T + 1 →
      (α + β ≠ 0 → 1 ≤ midxAbs α' + midxAbs β') → ‖wirt α' β' (cplx f) (H 0)‖ ≤ renMr n T K :=
    fun α' β' hord _ => by rw [hH0]; exact hf_bd α' β' hord
  have hMK : ∀ μ : Fin n → ℕ, ∀ r : Fin n, 1 ≤ midxAbs μ → midxAbs μ ≤ T + 1 →
      ‖wirt μ 0 (fun y => H y r) 0‖ ≤ renMG T := by
    intro μ r _ hμ
    exact norm_wirt_hol_cauchy hH_diff hH_bd (zero_mem_closedPolydiscR (by norm_num)) r μ hμ
  have hfb := Catlin.Cited.faaDiBruno_uniform_norm_le hV hU₀ hH_diff.differentiableOn hMaps
    (hf_cd.of_le (by simp)) hαβ h0V hMr0 hMf hMK
  have hmax : max (renMG T) 1 = renMG T := max_eq_left ((by norm_num : (1 : ℝ) ≤ 5).trans (five_le_renMG T))
  rw [hmax] at hfb
  exact hfb

private theorem fullCTnormScalar_mono_deg {n T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (K : Set (Cn n))
    (g : Cn n → ℂ) : fullCTnormScalar T₁ K g ≤ fullCTnormScalar T₂ K g := by
  unfold fullCTnormScalar
  rw [NNReal.coe_le_coe]
  refine Finset.sup_mono fun p hp => ?_
  rw [Catlin.Standard.Calculus.mem_biMidxLe] at hp ⊢
  exact hp.trans hT

private theorem admissible_isUpperTriangular {n : ℕ} {k : Fin n} {G : Cn n → Cn n}
    (hG : AdmissibleMap k G)
    (hk_fix : ∀ (i : Fin n) (z : Cn n), i ≠ k → G z i = z i) :
    IsUpperTriangularMap G := by
  intro m z w hzw
  by_cases hmk : m = k
  · subst hmk
    exact hG.tail_dep m le_rfl z w hzw
  · dsimp only
    rw [hk_fix m z hmk, hk_fix m w hmk]
    exact hzw m le_rfl

private theorem isTailTranslation_of_fix_ne {n μ : ℕ} {j : Fin μ} {G : Cn n → Cn n}
    (hj_fix : ∀ (i : Fin n) (z : Cn n), i.val ≠ j.val → G z i = z i) :
    IsTailTranslationFrom μ G := by
  intro m hm
  refine ⟨0, fun z => ?_⟩
  have hne : m.val ≠ j.val := by have := j.isLt; omega
  rw [hj_fix m z hne, add_zero]

private theorem foldr_comp_init {α : Type*} (L : _root_.List (α → α)) (g : α → α) :
    L.foldr Function.comp g = (L.foldr Function.comp _root_.id) ∘ g := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [_root_.List.foldr_cons, ih]
    rfl

private theorem foldr_comp_append {α : Type*} (L₁ L₂ : _root_.List (α → α)) :
    (L₁ ++ L₂).foldr Function.comp _root_.id =
      (L₁.foldr Function.comp _root_.id) ∘ (L₂.foldr Function.comp _root_.id) := by
  rw [_root_.List.foldr_append, foldr_comp_init]

private theorem list_take_succ_ofFn {μ : ℕ} {α : Type*} (F : Fin μ → α) (m : ℕ) (hm : m < μ) :
    (_root_.List.ofFn F).take (m + 1) = (_root_.List.ofFn F).take m ++ [F ⟨m, hm⟩] := by
  have hlen : m < (_root_.List.ofFn F).length := by simpa using hm
  rw [_root_.List.take_add_one, _root_.List.getElem?_eq_getElem hlen]
  simp [_root_.List.getElem_ofFn]

private theorem list_drop_eq_cons_ofFn {μ : ℕ} {α : Type*} (F : Fin μ → α) (k : ℕ) (hk : k < μ) :
    (_root_.List.ofFn F).drop k = F ⟨k, hk⟩ :: (_root_.List.ofFn F).drop (k + 1) := by
  have hlen : k < (_root_.List.ofFn F).length := by simpa using hk
  rw [_root_.List.drop_eq_getElem_cons hlen]
  simp [_root_.List.getElem_ofFn]

private theorem list_foldr_comp_leftInv {α : Type*} :
    ∀ (L₁ L₂ : _root_.List (α → α)), L₁.length = L₂.length →
      (∀ (i : ℕ) (h₁ : i < L₁.length) (h₂ : i < L₂.length), Function.LeftInverse L₂[i] L₁[i]) →
      Function.LeftInverse (L₂.reverse.foldr Function.comp _root_.id) (L₁.foldr Function.comp _root_.id)
  | [], [], _, _ => fun _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | a :: as, b :: bs, hlen, hinv => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have h0 : Function.LeftInverse b a := hinv 0 (by simp) (by simp)
    have htail : ∀ (i : ℕ) (h₁ : i < as.length) (h₂ : i < bs.length),
        Function.LeftInverse bs[i] as[i] :=
      fun i h₁ h₂ => hinv (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
    have ih := list_foldr_comp_leftInv as bs hlen' htail
    intro x
    rw [_root_.List.reverse_cons, foldr_comp_append, _root_.List.foldr_cons]
    simp only [Function.comp_apply, _root_.List.foldr_cons, _root_.List.foldr_nil, id_eq]
    rw [h0 (_root_.List.foldr Function.comp _root_.id as x)]
    exact ih x

private theorem list_foldr_comp_rightInv {α : Type*} :
    ∀ (L₁ L₂ : _root_.List (α → α)), L₁.length = L₂.length →
      (∀ (i : ℕ) (h₁ : i < L₁.length) (h₂ : i < L₂.length), Function.RightInverse L₂[i] L₁[i]) →
      Function.RightInverse (L₂.reverse.foldr Function.comp _root_.id) (L₁.foldr Function.comp _root_.id)
  | [], [], _, _ => fun _ => rfl
  | _ :: _, [], h, _ => by simp at h
  | [], _ :: _, h, _ => by simp at h
  | a :: as, b :: bs, hlen, hinv => by
    have hlen' : as.length = bs.length := by simpa using hlen
    have h0 : Function.RightInverse b a := hinv 0 (by simp) (by simp)
    have htail : ∀ (i : ℕ) (h₁ : i < as.length) (h₂ : i < bs.length),
        Function.RightInverse bs[i] as[i] :=
      fun i h₁ h₂ => hinv (i + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
    have ih := list_foldr_comp_rightInv as bs hlen' htail
    intro y
    rw [_root_.List.reverse_cons, foldr_comp_append, _root_.List.foldr_cons]
    simp only [Function.comp_apply, _root_.List.foldr_cons, _root_.List.foldr_nil, id_eq]
    rw [ih (b y)]
    exact h0 y

private theorem list_foldr_comp_holPoly {n : ℕ} :
    ∀ (L : _root_.List (Cn n → Cn n)), (∀ F ∈ L, IsHolPolyMap F) →
      IsHolPolyMap (L.foldr Function.comp _root_.id)
  | [], _ => IsHolPolyMap.id
  | F :: Fs, h => by
    rw [_root_.List.foldr_cons]
    exact (h F (by simp)).comp (list_foldr_comp_holPoly Fs fun G hG => h G (by simp [hG]))

private theorem list_foldr_comp_upperTriangular {n : ℕ} :
    ∀ (L : _root_.List (Cn n → Cn n)), (∀ F ∈ L, IsUpperTriangularMap F) →
      IsUpperTriangularMap (L.foldr Function.comp _root_.id)
  | [], _ => IsUpperTriangularMap.id
  | F :: Fs, h => by
    rw [_root_.List.foldr_cons]
    exact (h F (by simp)).comp (list_foldr_comp_upperTriangular Fs fun G hG => h G (by simp [hG]))

private theorem list_foldr_comp_tailTranslation {n k : ℕ} :
    ∀ (L : _root_.List (Cn n → Cn n)), (∀ F ∈ L, IsTailTranslationFrom k F) →
      IsTailTranslationFrom k (L.foldr Function.comp _root_.id)
  | [], _ => IsTailTranslationFrom.id k
  | F :: Fs, h => by
    rw [_root_.List.foldr_cons]
    exact (h F (by simp)).comp (list_foldr_comp_tailTranslation Fs fun G hG => h G (by simp [hG]))

private theorem list_foldr_comp_zero {n : ℕ} :
    ∀ (L : _root_.List (Cn n → Cn n)), (∀ F ∈ L, F 0 = 0) →
      (L.foldr Function.comp _root_.id) 0 = 0
  | [], _ => rfl
  | F :: Fs, h => by
    rw [_root_.List.foldr_cons]
    change F ((Fs.foldr Function.comp _root_.id) 0) = 0
    rw [list_foldr_comp_zero Fs fun G hG => h G (by simp [hG])]
    exact h F (by simp)

private theorem ctnorm_const_le {n T : ℕ} {K : Set (Cn n)} {w₀ : Cn n} {η : ℝ}
    (hη : 0 ≤ η) (hw₀ : supNorm w₀ ≤ η) :
    CTnorm T K (fun _ : Cn n => w₀) ≤ η := by
  refine CTnorm_le_of_bound hη fun i ν _ _ _ => ?_
  by_cases hν0 : ν = 0
  · subst hν0
    simpa [Catlin.wirtDir_zero] using (Catlin.Cited.norm_coord_le_cnSupNorm w₀ i).trans hw₀
  · have hex : ∃ j : Fin n, ν j ≠ 0 := not_forall.mp fun h => hν0 (funext h)
    obtain ⟨j, hj⟩ := hex
    have hpos : 1 ≤ midxAbs ν + midxAbs (0 : Fin n → ℕ) := by
      have hle : ν j ≤ midxAbs ν := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      have hj1 : 1 ≤ ν j := Nat.pos_of_ne_zero hj
      omega
    rw [wirt_const_of_pos (w₀ i) hpos _]
    simpa using hη

private theorem ctnorm_add_const_le {n T : ℕ} {ρ : ℝ} {G : Cn n → Cn n}
    (hG_diff : Differentiable ℂ G) {w₀ : Cn n} {η : ℝ} (hη : 0 ≤ η) (hw₀ : supNorm w₀ ≤ η) :
    CTnorm T (closedPolydiscR n ρ) ((fun u => u + w₀) ∘ G - _root_.id) ≤
      CTnorm T (closedPolydiscR n ρ) (G - _root_.id) + η := by
  have hsplit : (fun u : Cn n => u + w₀) ∘ G - _root_.id = (G - _root_.id) + (fun _ => w₀) := by
    ext u i
    simp [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsplit]
  exact (CTnorm_add_le (isCompact_closedPolydiscR ρ) (hG_diff.sub differentiable_id)
    (differentiable_const w₀)).trans
    (add_le_add le_rfl (ctnorm_const_le hη hw₀))

private theorem ctnorm_comp_sub_const_le {n T : ℕ} {F : Cn n → Cn n}
    (hF_diff : Differentiable ℂ F) {w₀ : Cn n} {η B : ℝ}
    (hη : 0 ≤ η) (hη_half : η ≤ 1 / 2) (hw₀ : supNorm w₀ ≤ η) (hB : 0 ≤ B)
    (hF_bd : CTnorm T (closedPolydiscR n 5) (F - _root_.id) ≤ B * η) :
    CTnorm T (closedPolydiscR n 4) (F ∘ (fun z => z - w₀) - _root_.id) ≤ (B + 1) * η := by
  refine CTnorm_le_of_bound (by positivity) fun i ν hν z hz => ?_
  have hz5 : z - w₀ ∈ closedPolydiscR n 5 := by
    intro j
    have hzj : ‖z j‖ ≤ 4 := hz j
    have hwj : ‖w₀ j‖ ≤ η := (Catlin.Cited.norm_coord_le_cnSupNorm w₀ j).trans hw₀
    calc ‖(z - w₀) j‖ = ‖z j - w₀ j‖ := rfl
      _ ≤ ‖z j‖ + ‖w₀ j‖ := norm_sub_le _ _
      _ ≤ 4 + 1 / 2 := by linarith
      _ ≤ 5 := by norm_num
  by_cases hν0 : ν = 0
  · subst hν0
    have h1 : ‖F (z - w₀) i - (z - w₀) i‖ ≤ B * η := by
      have hsub := norm_wirt_le_CTnorm (isCompact_closedPolydiscR 5)
        (hF_diff.sub (differentiable_id : Differentiable ℂ (_root_.id : Cn n → Cn n)))
        (i := i) (show midxAbs (0 : Fin n → ℕ) ≤ T by simp) hz5
      have h1' : ‖(F - (_root_.id : Cn n → Cn n)) (z - w₀) i‖ ≤ B * η := by
        simpa [Catlin.wirtDir_zero] using hsub.trans hF_bd
      simpa using h1'
    have h2 : ‖w₀ i‖ ≤ η := (Catlin.Cited.norm_coord_le_cnSupNorm w₀ i).trans hw₀
    have heq : wirt 0 0 (fun w => ((F ∘ (fun z => z - w₀) - (_root_.id : Cn n → Cn n)) w) i) z =
        (F (z - w₀) i - (z - w₀) i) - w₀ i := by
      simp
      ring
    rw [heq]
    calc ‖(F (z - w₀) i - (z - w₀) i) - w₀ i‖
        ≤ ‖F (z - w₀) i - (z - w₀) i‖ + ‖w₀ i‖ := norm_sub_le _ _
      _ ≤ B * η + η := add_le_add h1 h2
      _ = (B + 1) * η := by ring
  · have hF_cd : ContDiffOn ℝ ∞ (fun w => F w i) Set.univ :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp hF_diff).differentiableOn.contDiffOn_real
        isOpen_univ le_rfl
    have hId_cd : ContDiffOn ℝ ∞ (fun w : Cn n => w i) Set.univ :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
    have hF_sub_diff : Differentiable ℂ (F - (_root_.id : Cn n → Cn n)) :=
      hF_diff.sub differentiable_id
    have hdiff_cd : ContDiffOn ℝ ∞ (fun w : Cn n => F w i - w i) Set.univ :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp hF_sub_diff).differentiableOn.contDiffOn_real
        isOpen_univ le_rfl
    have hFc_sub_cd : ContDiffOn ℝ ∞ (fun w : Cn n => F (w - w₀) i - w i) Set.univ :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp
        ((hF_diff.comp (differentiable_id.sub_const w₀)).sub differentiable_id)).differentiableOn.contDiffOn_real
        isOpen_univ le_rfl
    have hsum1 : (fun w : Cn n => F (w - w₀) i) =
        (fun w => F (w - w₀) i - w i) + (fun w => w i) := funext fun w => by simp [sub_add_cancel]
    have hsum2 : (fun w : Cn n => F w i) =
        (fun w => F w i - w i) + (fun w => w i) := funext fun w => by simp [sub_add_cancel]
    have hcomp_add : (fun w : Cn n => F (w - w₀) i) =
        (fun w => F w i) ∘ (fun u => u + (-w₀)) := by
      ext w; simp [sub_eq_add_neg]
    have hid_eq : wirt ν 0 (fun w : Cn n => w i) z =
        wirt ν 0 (fun w : Cn n => w i) (z + -w₀) := by
      rw [wirt_coord_eq, wirt_coord_eq]
      simp [hν0]
    have hw_eq : wirt ν 0 (fun w : Cn n => F (w - w₀) i - w i) z + wirt ν 0 (fun w : Cn n => w i) z =
        wirt ν 0 (fun w : Cn n => F w i - w i) (z - w₀) + wirt ν 0 (fun w : Cn n => w i) z := by
      rw [← wirt_add_on ν 0 hFc_sub_cd hId_cd isOpen_univ (by simp) (Set.mem_univ z), ← hsum1,
        hcomp_add, wirt_comp_add_const isOpen_univ hF_cd (-w₀) ν 0 (Set.mem_univ _),
        hsum2, wirt_add_on ν 0 hdiff_cd hId_cd isOpen_univ (by simp) (Set.mem_univ _),
        hid_eq, ← sub_eq_add_neg]
    have hw_diff : wirt ν 0 (fun w : Cn n => ((F ∘ (fun u => u - w₀) - (_root_.id : Cn n → Cn n)) w) i) z =
        wirt ν 0 (fun w : Cn n => F w i - w i) (z - w₀) :=
      add_right_cancel hw_eq
    rw [hw_diff]
    have hle := norm_wirt_le_CTnorm (isCompact_closedPolydiscR 5) hF_sub_diff (i := i) hν hz5
    calc ‖wirt ν 0 (fun w => F w i - w i) (z - w₀)‖
        ≤ B * η := hle.trans hF_bd
      _ ≤ (B + 1) * η := by nlinarith

private theorem dz_cplx_eq_zero_of_fderiv_zero {n : ℕ} {f : Cn n → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hf0 : fderiv ℝ f 0 = 0) (j : Fin n) :
    dz j (cplx f) 0 = 0 := by
  have hc : HasFDerivAt (cplx f) (0 : Cn n →L[ℝ] ℂ) 0 := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp 0 hf.hasFDerivAt)
    rwa [hf0, ContinuousLinearMap.comp_zero] at h
  have hf_eq : fderiv ℝ (cplx f) 0 = 0 := hc.fderiv
  simp [dz, Catlin.dzDir, hf_eq]

private theorem wirt_two_re_at_zero {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    wirt α β (fun w : Cn n => 2 * ((w k).re : ℂ)) 0 =
      (if β = 0 then (if α = Pi.single k 1 then 1 else 0) else 0) +
      (if α = 0 then (if β = Pi.single k 1 then 1 else 0) else 0) := by
  have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) =
      (fun w => w k) + (fun w => conj (w k)) := funext fun w => by
    apply Complex.ext <;> (simp [Complex.ofReal_re, Complex.ofReal_im]; try ring)
  have hcd1 : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have hcd2 : ContDiffOn ℝ ∞ (fun w : Cn n => conj (w k)) Set.univ :=
    Complex.conjCLE.contDiff.comp_contDiffOn hcd1
  rw [heq, wirt_add_on α β hcd1 hcd2 isOpen_univ (by simp) (Set.mem_univ 0),
    wirt_coord_eq, wirt_conj_coord_eq]
  have hne : (Pi.single k 1 : Fin n → ℕ) ≠ 0 := fun h => by
    have := congrFun h k
    simp at this
  by_cases hα0 : α = 0 <;> by_cases hβ0 : β = 0 <;> simp [hα0, hβ0, hne.symm]

private theorem wirt_normSq_at_zero {n : ℕ} (k : Fin n) (α β : Fin n → ℕ) :
    wirt α β (fun w : Cn n => (‖w k‖ : ℂ) ^ 2) 0 =
      (if α = Pi.single k 1 then 1 else 0) * (if β = Pi.single k 1 then 1 else 0) := by
  rw [wirt_normSq_coord_eq, wirt_coord_eq, wirt_conj_coord_eq]
  have hne : (Pi.single k 1 : Fin n → ℕ) ≠ 0 := fun h => by
    have := congrFun h k
    simp at this
  by_cases hα0 : α = 0 <;> by_cases hβ0 : β = 0 <;> simp [hα0, hβ0, hne.symm]

private theorem r1_satisfiesP1_and_P2At {n T p μ : ℕ} {R : ℝ} (hR1 : 1 < R)
    {S_pt : StandingData n} (hST : S_pt.T = T) {K : ConstPackage}
    (sys : Tracked R S_pt K p μ) :
    SatisfiesP1 T (sys.rSys ⟨0, S_pt.n_pos⟩) ∧
    ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → SatisfiesP2At T j (sys.rSys ⟨0, S_pt.n_pos⟩) := by
  let r1 : Cn n → ℝ := sys.rSys ⟨0, S_pt.n_pos⟩
  have hr1_cd : ContDiffOn ℝ ∞ (cplx r1) (polydiscR n R) := sys.smooth_r1.cplx
  let qfn1 : Cn n → ℂ := fun w => 2 * ((w ⟨0, S_pt.n_pos⟩).re : ℂ)
  let qterm : Fin n → Cn n → ℂ := fun k w =>
    if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0
  let qfn2 : Cn n → ℂ := fun w => ∑ k : Fin n, qterm k w
  have hq1_cd : ContDiffOn ℝ ∞ qfn1 Set.univ := by
    have heq : qfn1 = (fun w : Cn n => w ⟨0, S_pt.n_pos⟩) + (fun w : Cn n => conj (w ⟨0, S_pt.n_pos⟩)) :=
      funext fun w => by apply Complex.ext <;> (simp [qfn1, Complex.ofReal_re, Complex.ofReal_im]; try ring)
    rw [heq]
    exact (((EuclideanSpace.proj ⟨0, S_pt.n_pos⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
      (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj ⟨0, S_pt.n_pos⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
  have hqt_cd : ∀ k : Fin n, ContDiffOn ℝ ∞ (qterm k) Set.univ := fun k => by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · have heq : qterm k = (fun w : Cn n => w k) * (fun w : Cn n => conj (w k)) :=
        funext fun w => by
          simp only [qterm, hk]
          have h := Complex.mul_conj (w k)
          rw [Complex.normSq_eq_norm_sq] at h
          simpa using h.symm
      rw [heq]
      exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.mul
        (Complex.conjCLE.contDiff.comp
          ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
    · have heq : qterm k = fun _ => 0 := funext fun w => by simp [qterm, hk]
      rw [heq]; exact contDiffOn_const
  have hq2_cd : ContDiffOn ℝ ∞ qfn2 Set.univ := ContDiffOn.sum fun k _ => hqt_cd k
  have hR1_cd : ContDiffOn ℝ ∞ (cplx sys.R₁) (polydiscR n R) := sys.cl_v_smooth.cplx
  have h0_R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR (zero_lt_one.trans hR1)
  have hev : cplx r1 =ᶠ[nhds 0] (fun w => qfn1 w + qfn2 w) + cplx sys.R₁ := by
    filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
    change ((sys.rSys ⟨0, S_pt.n_pos⟩ w : ℝ) : ℂ) = qfn1 w + qfn2 w + (sys.R₁ w : ℂ)
    rw [sys.cl_v_eq w hw]
    push_cast
    simp only [qfn1, qfn2, qterm]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) rfl (Finset.sum_congr rfl fun k _ => ?_)) rfl
    split_ifs <;> simp
  have hwirt_split : ∀ α β : Fin n → ℕ,
      wirt α β (cplx r1) 0 =
        wirt α β qfn1 0 + (∑ k : Fin n, wirt α β (qterm k) 0) + wirt α β (cplx sys.R₁) 0 := by
    intro α β
    have hq12_eq : (fun w => qfn1 w + qfn2 w) = qfn1 + qfn2 := rfl
    rw [wirt_congr_of_eventuallyEq α β hev,
      wirt_add_on α β ((hq1_cd.mono (Set.subset_univ _)).add (hq2_cd.mono (Set.subset_univ _)))
        hR1_cd (isOpen_polydiscR R) (by simp) h0_R,
      hq12_eq, wirt_add_on α β hq1_cd hq2_cd isOpen_univ (by simp) (Set.mem_univ 0),
      wirt_sum_on α β Finset.univ (fun k _ => hqt_cd k) isOpen_univ (by simp) (Set.mem_univ 0)]
  have hr1_zero : r1 0 = 0 := by
    change sys.rSys ⟨0, S_pt.n_pos⟩ 0 = 0
    rw [sys.cl_ii_r1 0 h0_R, sys.cl_ii_origin, S_pt.r_z₀'_eq_zero, mul_zero]
  have hr1_dz0 : dz ⟨0, S_pt.n_pos⟩ (cplx r1) 0 = 1 := by
    have hdz_w : dz ⟨0, S_pt.n_pos⟩ (cplx r1) 0 =
        wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx r1) 0 := by
      have := dz_wirt_on ⟨0, S_pt.n_pos⟩ 0 0 hr1_cd (isOpen_polydiscR R) (by simp) h0_R
      simpa [Catlin.wirtDir_zero] using this
    rw [hdz_w, hwirt_split (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0]
    have h1 : wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 qfn1 0 = 1 := by
      simp [qfn1, wirt_two_re_at_zero]
    have h2 : (∑ k : Fin n, wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (qterm k) 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
        rw [hqeq, wirt_normSq_at_zero]
        have hne : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
          have := congrFun h k
          simp at this
        simp [hne]
      · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
        rw [hqeq]
        exact wirt_zero_fn_all _ 0 0
    have h3 : wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx sys.R₁) 0 = 0 := by
      have hdz_R1 : dz ⟨0, S_pt.n_pos⟩ (cplx sys.R₁) 0 =
          wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx sys.R₁) 0 := by
        have := dz_wirt_on ⟨0, S_pt.n_pos⟩ 0 0 hR1_cd (isOpen_polydiscR R) (by simp) h0_R
        simpa [Catlin.wirtDir_zero] using this
      rw [← hdz_R1]
      exact dz_cplx_eq_zero_of_fderiv_zero
        ((sys.cl_v_smooth.contDiffAt ((isOpen_polydiscR R).mem_nhds h0_R)).differentiableAt (by simp))
        sys.cl_v_dzero ⟨0, S_pt.n_pos⟩
    rw [h1, h2, h3, add_zero, add_zero]
  have hr1_PJ : SatisfiesPJ T ⟨0, S_pt.n_pos⟩ r1 := by
    intro α hα1 hαT hα_zero
    rw [hwirt_split α 0]
    have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα1
    have hα0 : α ⟨0, S_pt.n_pos⟩ = 0 := hα_zero ⟨0, S_pt.n_pos⟩ le_rfl
    have hne0 : α ≠ Pi.single ⟨0, S_pt.n_pos⟩ 1 := fun h => by
      have := congrFun h ⟨0, S_pt.n_pos⟩
      simp [hα0] at this
    have h1 : wirt α 0 qfn1 0 = 0 := by simp [qfn1, wirt_two_re_at_zero, hne0, hα_ne]
    have h2 : (∑ k : Fin n, wirt α 0 (qterm k) 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
        rw [hqeq, wirt_normSq_at_zero]
        have hne : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
          have := congrFun h k
          simp at this
        simp [hne]
      · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
        rw [hqeq]
        exact wirt_zero_fn_all _ 0 0
    have h3 : wirt α 0 (cplx sys.R₁) 0 = 0 :=
      sys.cl_v_a α hα0 hα1 (by omega)
    rw [h1, h2, h3, add_zero, add_zero]
  refine ⟨(satisfiesP1_iff T r1).mpr ⟨hr1_zero, hr1_dz0, hr1_PJ⟩, ?_⟩
  intro j hj1 hjp
  refine ⟨?_, ?_⟩
  · have hev_dzb : dzbar j (cplx r1) =ᶠ[nhds 0] wirt 0 (Pi.single j 1) (cplx r1) := by
      filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
      have h1 := dzbar_wirt_on j 0 0 hr1_cd (isOpen_polydiscR R) (by simp) hw
      simpa [Catlin.wirtDir_zero] using h1
    have hdz_w : dz j (wirt 0 (Pi.single j 1) (cplx r1)) 0 =
        wirt (Pi.single j 1) (Pi.single j 1) (cplx r1) 0 := by
      have := dz_wirt_on j 0 (Pi.single j 1) hr1_cd (isOpen_polydiscR R) (by simp) h0_R
      simpa using this
    rw [dz_congr_of_eventuallyEq hev_dzb j, hdz_w, hwirt_split (Pi.single j 1) (Pi.single j 1)]
    have h1 : wirt (Pi.single j 1) (Pi.single j 1) qfn1 0 = 0 := by
      have hne : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := fun h => by
        have := congrFun h j
        simp at this
      simp [qfn1, wirt_two_re_at_zero, hne]
    have h2 : (∑ k : Fin n, wirt (Pi.single j 1) (Pi.single j 1) (qterm k) 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · have hqeq : qterm j = fun w => (‖w j‖ : ℂ) ^ 2 :=
          funext fun w => by simp [qterm, hj1, hjp]
        rw [hqeq, wirt_normSq_at_zero]
        simp
      · intro k _ hkj
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
        · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
          rw [hqeq, wirt_normSq_at_zero]
          have hne : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
            have := congrFun h j
            simp [hkj.symm] at this
          simp [hne]
        · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
          rw [hqeq]
          exact wirt_zero_fn_all _ _ 0
      · intro hmem; exact (hmem (Finset.mem_univ j)).elim
    have h3 : wirt (Pi.single j 1) (Pi.single j 1) (cplx sys.R₁) 0 = 0 := by
      have hev_R1 : dzbar j (cplx sys.R₁) =ᶠ[nhds 0] wirt 0 (Pi.single j 1) (cplx sys.R₁) := by
        filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
        have h1 := dzbar_wirt_on j 0 0 hR1_cd (isOpen_polydiscR R) (by simp) hw
        simpa [Catlin.wirtDir_zero] using h1
      have hdz_R1 : dz j (wirt 0 (Pi.single j 1) (cplx sys.R₁)) 0 =
          wirt (Pi.single j 1) (Pi.single j 1) (cplx sys.R₁) 0 := by
        have := dz_wirt_on j 0 (Pi.single j 1) hR1_cd (isOpen_polydiscR R) (by simp) h0_R
        simpa using this
      rw [← hdz_R1, ← dz_congr_of_eventuallyEq hev_R1 j]
      exact sys.cl_v_b j hj1 hjp
    rw [h1, h2, h3, zero_add, add_zero]
  · rw [satisfiesLJ_iff_unitMidx]
    intro α hα1 hαT hα_zero
    rw [hwirt_split α (unitMidx j)]
    have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα1
    have hj_ne : unitMidx j ≠ 0 := fun h0 => by
      have := congrFun h0 j
      simp [unitMidx] at this
    have h1 : wirt α (unitMidx j) qfn1 0 = 0 := by
      simp [qfn1, wirt_two_re_at_zero, hα_ne, hj_ne]
    have h2 : (∑ k : Fin n, wirt α (unitMidx j) (qterm k) 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
      · have hqeq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
        rw [hqeq, wirt_normSq_at_zero]
        by_cases hkj : k = j
        · subst hkj
          have hne : α ≠ Pi.single k 1 := fun h => by
            have := congrFun h k
            rw [hα_zero k le_rfl] at this
            simp at this
          simp [hne]
        · have hne : unitMidx j ≠ Pi.single k 1 := fun h => by
            have := congrFun h j
            simp [unitMidx, Ne.symm hkj] at this
          simp [hne]
      · have hqeq : qterm k = (0 : Cn n → ℂ) := funext fun w => by simp [qterm, hk]
        rw [hqeq]
        exact wirt_zero_fn_all _ _ 0
    have h3 : wirt α (unitMidx j) (cplx sys.R₁) 0 = 0 := by
      rw [wirt_single_bar_eq]
      exact sys.cl_v_c j α hj1 hjp (by omega) hα_zero
    rw [h1, h2, h3, zero_add, add_zero]

private theorem rk_satisfiesPJ {n T p μ : ℕ} {R : ℝ} (hR1 : 1 < R)
    {S_pt : StandingData n} (hST : S_pt.T = T) {K : ConstPackage}
    (sys : Tracked R S_pt K p μ) {k : Fin n} (hk_p : p + 1 ≤ k.val) (hk_μ : k.val < μ) :
    dz k (cplx (sys.rSys k)) 0 = 1 ∧ SatisfiesPJ T k (sys.rSys k) := by
  let rk : Cn n → ℝ := sys.rSys k
  have hrk_cd : ContDiffOn ℝ ∞ (cplx rk) (polydiscR n R) :=
    (sys.smooth_rk k hk_p hk_μ).cplx
  let qfn : Cn n → ℂ := fun w => 2 * ((w k).re : ℂ)
  have hq_cd : ContDiffOn ℝ ∞ qfn Set.univ := by
    have heq : qfn = (fun w : Cn n => w k) + (fun w : Cn n => conj (w k)) :=
      funext fun w => by apply Complex.ext <;> (simp [qfn, Complex.ofReal_re, Complex.ofReal_im]; try ring)
    rw [heq]
    exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
      (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
  have hRk_cd : ContDiffOn ℝ ∞ (cplx (sys.Rk k)) (polydiscR n R) :=
    (sys.cl_vi_smooth k hk_p hk_μ).cplx
  have h0_R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR (zero_lt_one.trans hR1)
  have hev : cplx rk =ᶠ[nhds 0] qfn + cplx (sys.Rk k) := by
    filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
    change ((sys.rSys k w : ℝ) : ℂ) = qfn w + (sys.Rk k w : ℂ)
    rw [sys.cl_vi_eq k hk_p hk_μ w hw]
    push_cast
    simp [qfn]
  have hwirt_split : ∀ α β : Fin n → ℕ,
      wirt α β (cplx rk) 0 = wirt α β qfn 0 + wirt α β (cplx (sys.Rk k)) 0 := by
    intro α β
    rw [wirt_congr_of_eventuallyEq α β hev,
      wirt_add_on α β (hq_cd.mono (Set.subset_univ _)) hRk_cd (isOpen_polydiscR R) (by simp) h0_R]
  refine ⟨?_, ?_⟩
  · have hdz_rk : dz k (cplx rk) 0 = wirt (Pi.single k 1) 0 (cplx rk) 0 := by
      have := dz_wirt_on k 0 0 hrk_cd (isOpen_polydiscR R) (by simp) h0_R
      simpa [Catlin.wirtDir_zero] using this
    change dz k (cplx rk) 0 = 1
    rw [hdz_rk, hwirt_split (Pi.single k 1) 0]
    have h1 : wirt (Pi.single k 1) 0 qfn 0 = 1 := by simp [qfn, wirt_two_re_at_zero]
    have h2 : wirt (Pi.single k 1) 0 (cplx (sys.Rk k)) 0 = 0 := by
      have hdz_Rk : dz k (cplx (sys.Rk k)) 0 = wirt (Pi.single k 1) 0 (cplx (sys.Rk k)) 0 := by
        have := dz_wirt_on k 0 0 hRk_cd (isOpen_polydiscR R) (by simp) h0_R
        simpa [Catlin.wirtDir_zero] using this
      rw [← hdz_Rk]
      exact sys.cl_vi_b k hk_p hk_μ
    rw [h1, h2, add_zero]
  · intro α hα1 hαT hα_zero
    rw [hwirt_split α 0]
    have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα1
    have hαk : α k = 0 := hα_zero k le_rfl
    have hne : α ≠ Pi.single k 1 := fun h => by
      have := congrFun h k
      simp [hαk] at this
    have h1 : wirt α 0 qfn 0 = 0 := by simp [qfn, wirt_two_re_at_zero, hne, hα_ne]
    have h2 : wirt α 0 (cplx (sys.Rk k)) 0 = 0 :=
      sys.cl_vi_a k hk_p hk_μ α hα1 (by omega) hα_zero
    rw [h1, h2, add_zero]

private theorem ctnorm_zero {n T : ℕ} (K : Set (Cn n)) :
    CTnorm T K (0 : Cn n → Cn n) = 0 := by
  refine le_antisymm ?_ (CTnorm_nonneg T K 0)
  refine CTnorm_le_of_bound le_rfl fun _ ν _ z _ => ?_
  change ‖wirt ν 0 (fun _ : Cn n => (0 : ℂ)) z‖ ≤ 0
  rw [wirt_zero_fn_all, norm_zero]

private theorem renStep1 {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n}
    {R : ℝ} (hR1 : 1 < R) {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {w₀ : Cn n} {η : ℝ} (hw₀_le : supNorm w₀ ≤ η)
    (hw₀_one : w₀ ∈ closedPolydiscR n 1) (hw₀_poly : w₀ ∈ polydiscR n R) :
    (∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ)) →
      ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ T + 1 →
        ∀ z ∈ closedPolydiscR n 1, ‖wirt α β (cplx (sys.rSys i)) z‖ ≤ renMr n T K) ∧
    (∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ)) →
      ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ T →
        ‖wirt α β (cplx (sys.rSys i ∘ (fun u => u + w₀))) 0 -
          wirt α β (cplx (sys.rSys i)) 0‖ ≤ renCdiff n T K * η) := by
  have hr_bd : ∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ)) →
      ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ T + 2 →
        ∀ z ∈ closedPolydiscR n 1, ‖wirt α β (cplx (sys.rSys i)) z‖ ≤ renMr n T K := by
    intro i hi α β hαβ z hz
    have h1 := norm_wirt_rSys_le hR1 sys hi le_rfl hR1 α β hz
    have hk := le_renKsum K hαβ
    unfold renMr
    linarith
  refine ⟨fun i hi α β hαβ z hz => hr_bd i hi α β (by omega) z hz, ?_⟩
  intro i hi α β hαβ
  have hri_cd : ContDiffOn ℝ ∞ (cplx (sys.rSys i)) (polydiscR n R) := by
    rcases hi with hi0 | ⟨hip, hiμ⟩
    · have heq : i = ⟨0, S_pt.n_pos⟩ := Fin.ext hi0
      subst heq; exact sys.smooth_r1.cplx
    · exact (sys.smooth_rk i hip hiμ).cplx
  have hcomp_eq : cplx (sys.rSys i ∘ (fun u => u + w₀)) =
      cplx (sys.rSys i) ∘ (fun u => u + w₀) := rfl
  have hw₀_add : (0 : Cn n) + w₀ ∈ polydiscR n R := by simpa using hw₀_poly
  rw [hcomp_eq, wirt_comp_add_const (isOpen_polydiscR R) hri_cd w₀ α β hw₀_add, zero_add]
  have hsub1 : closedPolydiscR n 1 ⊆ polydiscR n R :=
    fun z hz => closedPolydiscR_subset_polydiscR_of_lt hR1 hz
  have hgw_cd : ContDiffOn ℝ ∞ (wirt α β (cplx (sys.rSys i))) (polydiscR n R) :=
    Catlin.Standard.Calculus.wirt_contDiffOn_top hri_cd (isOpen_polydiscR R)
  have hdz : ∀ j : Fin n, ∀ z ∈ closedPolydiscR n 1,
      ‖dz j (wirt α β (cplx (sys.rSys i))) z‖ ≤ renMr n T K := by
    intro j z hz
    rw [dz_wirt_on j α β hri_cd (isOpen_polydiscR R) (by simp) (hsub1 hz)]
    refine hr_bd i hi (α + Pi.single j 1) β ?_ z hz
    have hs : midxAbs (α + Pi.single j 1) = midxAbs α + 1 := by
      simp [midxAbs, Finset.sum_add_distrib]
    omega
  have hdzbar : ∀ j : Fin n, ∀ z ∈ closedPolydiscR n 1,
      ‖dzbar j (wirt α β (cplx (sys.rSys i))) z‖ ≤ renMr n T K := by
    intro j z hz
    rw [dzbar_wirt_on j α β hri_cd (isOpen_polydiscR R) (by simp) (hsub1 hz)]
    refine hr_bd i hi α (β + Pi.single j 1) ?_ z hz
    have hs : midxAbs (β + Pi.single j 1) = midxAbs β + 1 := by
      simp [midxAbs, Finset.sum_add_distrib]
    omega
  have hmv := norm_sub_zero_of_wirt_le_on_closedPolydisc (isOpen_polydiscR R) hsub1 hgw_cd
    ((by norm_num : (0 : ℝ) ≤ 2).trans (two_le_renMr n T K)) hdz hdzbar hw₀_one
  have hcd_ge : 2 * (n : ℝ) * renMr n T K ≤ renCdiff n T K := by
    unfold renCdiff
    linarith [le_max_left (2 * (n : ℝ) * renMr n T K)
      ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * renMr n T K * (T : ℝ) * (2 : ℝ) ^ T)]
  calc ‖wirt α β (cplx (sys.rSys i)) w₀ - wirt α β (cplx (sys.rSys i)) 0‖
      ≤ 2 * (n : ℝ) * renMr n T K * supNorm w₀ := hmv
    _ ≤ renCdiff n T K * η :=
        mul_le_mul hcd_ge hw₀_le (Catlin.Cited.cnSupNorm_nonneg w₀)
          ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCdiff n T K))

private theorem renStep3 {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n}
    (hST : S_pt.T = T) {R : ℝ} (hR1 : 1 < R) {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {w₀ : Cn n} {η : ℝ} (hw₀_nn : 0 ≤ η) (hη_le : η ≤ renEtaRen n T K)
    (hw₀_one : w₀ ∈ closedPolydiscR n 1) (hw₀_poly : w₀ ∈ polydiscR n R)
    (hz'U : sys.ψ w₀ ∈ S_pt.U₀) (hz'f : sys.ψ w₀ ∈ frontier S_pt.Ω)
    (step1 :
      (∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ)) →
        ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ T + 1 →
          ∀ z ∈ closedPolydiscR n 1, ‖wirt α β (cplx (sys.rSys i)) z‖ ≤ renMr n T K) ∧
      (∀ (i : Fin n), (i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ)) →
        ∀ (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ T →
          ‖wirt α β (cplx (sys.rSys i ∘ (fun u => u + w₀))) 0 -
            wirt α β (cplx (sys.rSys i)) 0‖ ≤ renCdiff n T K * η)) :
    ∃ (N_step NInv_step : Fin μ → Cn n → Cn n),
      (∀ j : Fin μ,
        AdmissibleMap ⟨j.val, Nat.lt_of_lt_of_le j.isLt sys.hvn⟩ (N_step j) ∧
        AdmissibleMap ⟨j.val, Nat.lt_of_lt_of_le j.isLt sys.hvn⟩ (NInv_step j) ∧
        Function.LeftInverse (NInv_step j) (N_step j) ∧
        Function.RightInverse (NInv_step j) (N_step j) ∧
        (∀ (i : Fin n) (z : Cn n), i.val ≠ j.val → N_step j z i = z i) ∧
        (∀ (i : Fin n) (z : Cn n), i.val ≠ j.val → NInv_step j z i = z i) ∧
        CTnorm T (closedPolydiscR n 8) (N_step j - _root_.id) ≤ renCN n T K * η ∧
        CTnorm T (closedPolydiscR n 8) (NInv_step j - _root_.id) ≤ renCN n T K * η) ∧
      let H_all := (_root_.List.ofFn N_step).foldr Function.comp _root_.id
      SatisfiesP1 T ((sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_all) ∧
      (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
        SatisfiesP2At T j ((sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_all)) ∧
      (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
        dz k (cplx ((sys.rSys k ∘ (fun u => u + w₀)) ∘ H_all)) 0 = 1 ∧
        SatisfiesPJ T k ((sys.rSys k ∘ (fun u => u + w₀)) ∘ H_all)) := by
  have hTeq : max T 2 = T := by
    have := S_pt.three_le_T
    omega
  have hT3 : 3 ≤ T := hST ▸ S_pt.three_le_T
  have hU_tau : IsOpen ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R) :=
    (isOpen_polydiscR R).preimage (continuous_id.add continuous_const)
  have h0U_tau : (0 : Cn n) ∈ (fun u : Cn n => u + w₀) ⁻¹' polydiscR n R := by
    simpa using hw₀_poly
  have h_tau_cd : ContDiff ℝ ∞ (fun u : Cn n => u + w₀) := contDiff_id.add contDiff_const
  have hη_step_bound : ∀ {m : ℕ}, m ≤ n →
      renCdiff n T K * (1 + renBarr n T K m) * η ≤ 1 / 2 := by
    intro m hm
    have hbm := renBarr_mono n T K hm
    have hcd_pos : 0 < renCdiff n T K := lt_of_lt_of_le zero_lt_one (one_le_renCdiff n T K)
    have hbn_nn : 0 ≤ renBarr n T K n := renBarr_nonneg n T K n
    have hη_bd : η ≤ 1 / (2 * renCdiff n T K * (1 + renBarr n T K n)) :=
      hη_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    calc renCdiff n T K * (1 + renBarr n T K m) * η
        ≤ renCdiff n T K * (1 + renBarr n T K n) *
            (1 / (2 * renCdiff n T K * (1 + renBarr n T K n))) := by
          gcongr
      _ = 1 / 2 := by
          have hne1 : renCdiff n T K ≠ 0 := hcd_pos.ne'
          have hne2 : 1 + renBarr n T K n ≠ 0 := by linarith
          field_simp [hne1, hne2]
  have hBarr_eta_one : ∀ {m : ℕ}, m ≤ n → renBarr n T K m * η ≤ 1 := by
    intro m hm
    have h1 := hη_step_bound hm
    have hcd1 : 1 ≤ renCdiff n T K := one_le_renCdiff n T K
    have hb_nn : 0 ≤ renBarr n T K m := renBarr_nonneg n T K m
    nlinarith
  have h_f0_zero : (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) 0 = 0 := by
    dsimp only [Function.comp_apply]
    rw [zero_add, sys.cl_ii_r1 w₀ hw₀_poly]
    have hr0 : S_pt.r (sys.ψ w₀) = 0 := (S_pt.isDefiningOn.mem_frontier_iff_eq_zero hz'U).mp hz'f
    rw [hr0, mul_zero]
  have h_ind : ∀ (m : ℕ) (hmμ : m ≤ μ),
      ∃ (N_part NInv_part : Fin m → Cn n → Cn n),
        (∀ j : Fin m,
          AdmissibleMap ⟨j.val, Nat.lt_of_lt_of_le (j.isLt.trans_le hmμ) sys.hvn⟩ (N_part j) ∧
          AdmissibleMap ⟨j.val, Nat.lt_of_lt_of_le (j.isLt.trans_le hmμ) sys.hvn⟩ (NInv_part j) ∧
          Function.LeftInverse (NInv_part j) (N_part j) ∧
          Function.RightInverse (NInv_part j) (N_part j) ∧
          (∀ (i : Fin n) (z : Cn n), i.val ≠ j.val → N_part j z i = z i) ∧
          (∀ (i : Fin n) (z : Cn n), i.val ≠ j.val → NInv_part j z i = z i) ∧
          CTnorm T (closedPolydiscR n 8) (N_part j - _root_.id) ≤ renCNarr n T K j.val * η ∧
          CTnorm T (closedPolydiscR n 8) (NInv_part j - _root_.id) ≤ renCNarr n T K j.val * η) ∧
        let H_m := (_root_.List.ofFn N_part).foldr Function.comp _root_.id
        let ρ_m : ℝ := 4 + ((n - m : ℕ) : ℝ) / ((n : ℝ) + 1)
        CTnorm T (closedPolydiscR n ρ_m) (H_m - _root_.id) ≤ renBarr n T K m * η ∧
        (1 ≤ m → SatisfiesP1 T ((sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_m)) ∧
        (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → j.val < m →
          SatisfiesP2At T j ((sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_m)) ∧
        (∀ k : Fin n, p + 1 ≤ k.val → k.val < m →
          dz k (cplx ((sys.rSys k ∘ (fun u => u + w₀)) ∘ H_m)) 0 = 1 ∧
          SatisfiesPJ T k ((sys.rSys k ∘ (fun u => u + w₀)) ∘ H_m)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, Fin.elim0, fun j => Fin.elim0 j, ?_, ?_, ?_, ?_⟩
      · simp only [_root_.List.ofFn_zero, _root_.List.foldr_nil, sub_self, renBarr, zero_mul,
          ctnorm_zero, le_rfl]
      · intro h1; omega
      · intro j _ _ hj; omega
      · intro k _ hk; omega
    | succ m ih =>
      intro hm_succ
      have hm_le : m ≤ μ := Nat.le_of_succ_le hm_succ
      obtain ⟨N_part, NInv_part, hN_part, hHm_bd, hHm_P1, hHm_P2, hHm_PJ⟩ := ih hm_le
      let H_m : Cn n → Cn n := (_root_.List.ofFn N_part).foldr Function.comp _root_.id
      let ρ_m : ℝ := 4 + ((n - m : ℕ) : ℝ) / ((n : ℝ) + 1)
      let ρ_next : ℝ := 4 + ((n - (m + 1) : ℕ) : ℝ) / ((n : ℝ) + 1)
      have hm_lt_μ : m < μ := hm_succ
      have hm_lt_n : m < n := Nat.lt_of_lt_of_le hm_lt_μ sys.hvn
      let km : Fin n := ⟨m, hm_lt_n⟩
      have hHm_hol : IsHolPolyMap H_m := list_foldr_comp_holPoly _ fun G hG => by
        rw [_root_.List.mem_ofFn] at hG
        rcases hG with ⟨j, rfl⟩
        exact (hN_part j).1.isPolyAutomorphism.1
      have hHm_diff : Differentiable ℂ H_m := hHm_hol.differentiable
      have hHm0 : H_m 0 = 0 := list_foldr_comp_zero _ fun G hG => by
        rw [_root_.List.mem_ofFn] at hG
        rcases hG with ⟨j, rfl⟩
        exact (hN_part j).1.map_zero
      have hρm_ge4 : 4 ≤ ρ_m := by
        dsimp only [ρ_m]
        have : 0 ≤ ((n - m : ℕ) : ℝ) / ((n : ℝ) + 1) := by positivity
        linarith
      have hHm_4 : CTnorm T (closedPolydiscR n 4) (H_m - _root_.id) ≤ renBarr n T K m * η :=
        (CTnorm_mono_set (closedPolydiscR_mono hρm_ge4) (isCompact_closedPolydiscR ρ_m)
          (hHm_diff.sub differentiable_id)).trans hHm_bd
      have hHm_4_one : CTnorm T (closedPolydiscR n 4) (H_m - _root_.id) ≤ 1 :=
        hHm_4.trans (hBarr_eta_one hm_lt_n.le)
      have hHm_comp_diff : ∀ (i : Fin n) (hi : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ))
          (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ T →
          ‖wirt α β (cplx ((sys.rSys i ∘ (fun u => u + w₀)) ∘ H_m)) 0 -
            wirt α β (cplx (sys.rSys i)) 0‖ ≤ renCdiff n T K * (1 + renBarr n T K m) * η := by
        intro i hi α β hαβ
        have hri_cd : ContDiffOn ℝ ∞ (cplx (sys.rSys i)) (polydiscR n R) := by
          rcases hi with hi0 | ⟨hip, hiμ⟩
          · have heq : i = ⟨0, S_pt.n_pos⟩ := Fin.ext hi0
            subst heq; exact sys.smooth_r1.cplx
          · exact (sys.smooth_rk i hip hiμ).cplx
        have hf_cd : ContDiffAt ℝ (T : ℕ) (sys.rSys i ∘ (fun u => u + w₀)) 0 := by
          have h_real_cd : ContDiffOn ℝ ∞ (sys.rSys i) (polydiscR n R) := by
            rcases hi with hi0 | ⟨hip, hiμ⟩
            · have heq : i = ⟨0, S_pt.n_pos⟩ := Fin.ext hi0
              subst heq; exact sys.smooth_r1
            · exact sys.smooth_rk i hip hiμ
          have h_inf : ContDiffAt ℝ ∞ (sys.rSys i ∘ (fun u => u + w₀)) 0 :=
            (h_real_cd.comp h_tau_cd.contDiffOn (fun _ hu => hu)).contDiffAt
              (hU_tau.mem_nhds h0U_tau)
          exact h_inf.of_le (by simp)
        have hMr0 : 0 ≤ renMr n T K := (by norm_num : (0 : ℝ) ≤ 2).trans (two_le_renMr n T K)
        have hMf : ∀ α' β' : Fin n → ℕ, midxAbs α' + midxAbs β' ≤ T →
            ‖wirt α' β' (cplx (sys.rSys i ∘ (fun u => u + w₀))) 0‖ ≤ renMr n T K := by
          intro α' β' hα'β'
          rw [show cplx (sys.rSys i ∘ (fun u => u + w₀)) = cplx (sys.rSys i) ∘ (fun u => u + w₀) from rfl,
            wirt_comp_add_const (isOpen_polydiscR R) hri_cd w₀ α' β' (by simpa using hw₀_poly), zero_add]
          exact step1.1 i hi α' β' (hα'β'.trans (Nat.le_succ T)) w₀ hw₀_one
        have hcomp1 := norm_wirt_comp_sub_zero hHm_diff hHm0 (renBarr_nonneg n T K m) hw₀_nn
          (hBarr_eta_one hm_lt_n.le) hHm_4 hf_cd hMr0 hMf hαβ
        have hcomp1' : ‖wirt α β (cplx ((sys.rSys i ∘ (fun u => u + w₀)) ∘ H_m)) 0 -
            wirt α β (cplx (sys.rSys i ∘ (fun u => u + w₀))) 0‖ ≤
            renCdiff n T K * (renBarr n T K m * η) := by
          have hle : (Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * renMr n T K * (T : ℝ) * (2 : ℝ) ^ T ≤
              renCdiff n T K := by
            unfold renCdiff
            linarith [le_max_right (2 * (n : ℝ) * renMr n T K)
              ((Catlin.Cited.faaDiBrunoBound n T : ℝ) ^ 2 * renMr n T K * (T : ℝ) * (2 : ℝ) ^ T)]
          have hbh0 : 0 ≤ renBarr n T K m * η := mul_nonneg (renBarr_nonneg n T K m) hw₀_nn
          exact hcomp1.trans (mul_le_mul_of_nonneg_right hle hbh0)
        have hcomp2 := step1.2 i hi α β hαβ
        have htri : ‖wirt α β (cplx ((sys.rSys i ∘ (fun u => u + w₀)) ∘ H_m)) 0 -
            wirt α β (cplx (sys.rSys i)) 0‖ ≤
            ‖wirt α β (cplx ((sys.rSys i ∘ (fun u => u + w₀)) ∘ H_m)) 0 -
              wirt α β (cplx (sys.rSys i ∘ (fun u => u + w₀))) 0‖ +
            ‖wirt α β (cplx (sys.rSys i ∘ (fun u => u + w₀))) 0 -
              wirt α β (cplx (sys.rSys i)) 0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        calc ‖wirt α β (cplx ((sys.rSys i ∘ (fun u => u + w₀)) ∘ H_m)) 0 -
              wirt α β (cplx (sys.rSys i)) 0‖
            ≤ renCdiff n T K * (renBarr n T K m * η) + renCdiff n T K * η :=
              htri.trans (add_le_add hcomp1' hcomp2)
          _ = renCdiff n T K * (1 + renBarr n T K m) * η := by ring
      have hHm_full : ∀ (i : Fin n) (hi : i.val = 0 ∨ (p + 1 ≤ i.val ∧ i.val < μ)),
          fullCTnormScalar (T + 1) ({(0 : Cn n)} : Set (Cn n))
            (cplx ((sys.rSys i ∘ (fun u => u + w₀)) ∘ H_m)) ≤ renMunif n T K := by
        intro i hi
        have hri_cd : ContDiffOn ℝ ∞ (cplx (sys.rSys i)) (polydiscR n R) := by
          rcases hi with hi0 | ⟨hip, hiμ⟩
          · have heq : i = ⟨0, S_pt.n_pos⟩ := Fin.ext hi0
            subst heq; exact sys.smooth_r1.cplx
          · exact (sys.smooth_rk i hip hiμ).cplx
        have hf_cdOn : ContDiffOn ℝ ∞ (cplx (sys.rSys i ∘ (fun u => u + w₀)))
            ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R) :=
          hri_cd.comp h_tau_cd.contDiffOn fun _ hu => hu
        exact fullCTnormScalar_comp_le K hU_tau h0U_tau hf_cdOn
          (fun α β hαβ => by
            rw [show cplx (sys.rSys i ∘ (fun u => u + w₀)) = cplx (sys.rSys i) ∘ (fun u => u + w₀) from rfl,
              wirt_comp_add_const (isOpen_polydiscR R) hri_cd w₀ α β (by simpa using hw₀_poly), zero_add]
            exact step1.1 i hi α β hαβ w₀ hw₀_one)
          hHm_diff hHm0 hHm_4_one
      have hstep_m :
          ∃ (N_m NInv_m : Cn n → Cn n),
            AdmissibleMap km N_m ∧
            AdmissibleMap km NInv_m ∧
            Function.LeftInverse NInv_m N_m ∧
            Function.RightInverse NInv_m N_m ∧
            (∀ (i : Fin n) (z : Cn n), i.val ≠ m → N_m z i = z i) ∧
            (∀ (i : Fin n) (z : Cn n), i.val ≠ m → NInv_m z i = z i) ∧
            CTnorm T (closedPolydiscR n 8) (N_m - _root_.id) ≤ renCNarr n T K m * η ∧
            CTnorm T (closedPolydiscR n 8) (NInv_m - _root_.id) ≤ renCNarr n T K m * η ∧
            SatisfiesP1 T ((sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ (H_m ∘ N_m)) ∧
            (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → j.val < m + 1 →
              SatisfiesP2At T j ((sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ (H_m ∘ N_m))) ∧
            (∀ k : Fin n, p + 1 ≤ k.val → k.val < m + 1 →
              dz k (cplx ((sys.rSys k ∘ (fun u => u + w₀)) ∘ (H_m ∘ N_m))) 0 = 1 ∧
              SatisfiesPJ T k ((sys.rSys k ∘ (fun u => u + w₀)) ∘ (H_m ∘ N_m))) := by
        by_cases hm0 : m = 0
        · subst hm0
          let f₀ : Cn n → ℝ := sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)
          have hHm_id : H_m = _root_.id := rfl
          have hf₀_cdOn : ContDiffOn ℝ ∞ (cplx f₀) ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R) :=
            sys.smooth_r1.cplx.comp h_tau_cd.contDiffOn fun _ hu => hu
          have hf₀_cd : ContDiffAt ℝ (max T 2 + 1 : ℕ) f₀ 0 := by
            have h_inf : ContDiffAt ℝ ∞ f₀ 0 :=
              ((sys.smooth_r1.comp h_tau_cd.contDiffOn (fun _ hu => hu)).contDiffAt
                (hU_tau.mem_nhds h0U_tau))
            exact h_inf.of_le (by simp)
          have hP1_orig := (r1_satisfiesP1_and_P2At hR1 hST sys).1
          have hdz1 : dz ⟨0, S_pt.n_pos⟩ (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) 0 = 1 :=
            ((satisfiesP1_iff T _).mp hP1_orig).2.1
          have hPJ_orig : SatisfiesPJ T ⟨0, S_pt.n_pos⟩ (sys.rSys ⟨0, S_pt.n_pos⟩) :=
            ((satisfiesP1_iff T _).mp hP1_orig).2.2
          have hdz_diff : ‖dz ⟨0, S_pt.n_pos⟩ (cplx f₀) 0 - 1‖ ≤
              renCdiff n T K * (1 + renBarr n T K 0) * η := by
            have hdz_f₀ : dz ⟨0, S_pt.n_pos⟩ (cplx f₀) 0 =
                wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx f₀) 0 := by
              simpa [Catlin.wirtDir_zero] using
                dz_wirt_on ⟨0, S_pt.n_pos⟩ 0 0 hf₀_cdOn hU_tau (by simp) h0U_tau
            have hdz_orig : dz ⟨0, S_pt.n_pos⟩ (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) 0 =
                wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) 0 := by
              simpa [Catlin.wirtDir_zero] using
                dz_wirt_on ⟨0, S_pt.n_pos⟩ 0 0 sys.smooth_r1.cplx (isOpen_polydiscR R) (by simp)
                  (zero_mem_polydiscR (zero_lt_one.trans hR1))
            rw [hdz_f₀, ← hdz1, hdz_orig]
            have h1 : midxAbs (Pi.single ⟨0, S_pt.n_pos⟩ 1 : Fin n → ℕ) + midxAbs (0 : Fin n → ℕ) ≤ T := by
              rw [midxAbs_zero, add_zero]
              have hsum1 : midxAbs (Pi.single ⟨0, S_pt.n_pos⟩ 1 : Fin n → ℕ) = 1 := by
                simp [midxAbs]
              omega
            have hs1 := step1.2 ⟨0, S_pt.n_pos⟩ (Or.inl rfl) (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 h1
            simpa [renBarr] using hs1
          have hcd_η : renCdiff n T K * (1 + renBarr n T K 0) * η ≤ 1 / 2 :=
            hη_step_bound hm_lt_n.le
          have hdz_ne : dz ⟨0, S_pt.n_pos⟩ (cplx f₀) 0 ≠ 0 := by
            intro h0
            rw [h0, zero_sub, norm_neg, norm_one] at hdz_diff
            linarith
          have hfull_bd : fullCTnormScalar (max T 2) ({(0 : Cn n)} : Set (Cn n)) (cplx f₀) ≤
              renMunif n T K :=
            (fullCTnormScalar_mono_deg (by omega : max T 2 ≤ T + 1) _ _).trans
              (by simpa [H_m, hHm_id, Function.comp_id] using hHm_full ⟨0, S_pt.n_pos⟩ (Or.inl rfl))
          have hNPJ := (normalPureJet n (max T 2) (by omega)).choose_spec.choose_spec
          have hNPJ_k := hNPJ.2.2 (k := ⟨0, S_pt.n_pos⟩) hf₀_cd hdz_ne
          obtain ⟨h, ⟨hh_poly, hh_zero, hh_dep, hh_deg, hh_PJ⟩, _⟩ := hNPJ_k.1
          have h_res := hNPJ_k.2 h hh_poly hh_zero hh_dep hh_deg hh_PJ
          let a : ℂ := dz ⟨0, S_pt.n_pos⟩ (cplx f₀) 0
          let N₀ : Cn n → Cn n := coordShear ⟨0, S_pt.n_pos⟩ a⁻¹ h
          let N₀Inv : Cn n → Cn n := coordShearInv ⟨0, S_pt.n_pos⟩ a⁻¹ h
          have hN₀_adm : AdmissibleMap km N₀ := h_res.1.1
          have hN₀Inv_adm : AdmissibleMap km N₀Inv := h_res.1.2.1
          have hα_eta : ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ max T 2 →
              (∀ i : Fin n, i ≤ ⟨0, S_pt.n_pos⟩ → α i = 0) →
              ‖wirt α 0 (cplx f₀) 0‖ ≤ renCdiff n T K * (1 + renBarr n T K 0) * η := by
            intro α hα1 hαT hα_zero
            have h0_orig : wirt α 0 (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) 0 = 0 :=
              hPJ_orig α hα1 (hTeq ▸ hαT) hα_zero
            have hs1 := step1.2 ⟨0, S_pt.n_pos⟩ (Or.inl rfl) α 0
              (by rw [midxAbs_zero, add_zero, ← hTeq]; exact hαT)
            simpa [renBarr, h0_orig] using hs1
          have hnorm_sum : CTnorm (max T 2) (closedPolydiscR n 8) (N₀ - _root_.id) +
              CTnorm (max T 2) (closedPolydiscR n 8) (N₀Inv - _root_.id) ≤
              renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K 0) * η) :=
            h_res.2.2.2 hfull_bd hdz_diff hcd_η hα_eta
          have hcn_bd : renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K 0) * η) ≤
              renCNarr n T K 0 * η := by
            have hc1 : renCN1 n T (renMunif n T K) ≤ renCpert n T K := le_max_left _ _
            have hc2 : renCpert n T K * renCdiff n T K * (1 + renBarr n T K 0) ≤ renCNarr n T K 0 :=
              le_max_right _ _
            have hcd_nn : 0 ≤ renCdiff n T K := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCdiff n T K)
            have h1b : 0 ≤ 1 + renBarr n T K 0 := by linarith [renBarr_nonneg n T K 0]
            calc renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K 0) * η)
                ≤ renCpert n T K * (renCdiff n T K * (1 + renBarr n T K 0) * η) := by gcongr
              _ = (renCpert n T K * renCdiff n T K * (1 + renBarr n T K 0)) * η := by ring
              _ ≤ renCNarr n T K 0 * η := by gcongr
          refine ⟨N₀, N₀Inv, hN₀_adm, hN₀Inv_adm, h_res.1.2.2.1, h_res.1.2.2.2.1,
            fun i z hi => coordShear_apply_ne (Fin.ne_of_val_ne hi) a⁻¹ h z,
            fun i z hi => h_res.1.2.2.2.2.2 i z (Fin.ne_of_val_ne hi),
            ?_, ?_, ?_, ?_, ?_⟩
          · have h1 : CTnorm (max T 2) (closedPolydiscR n 8) (N₀ - _root_.id) ≤
                renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K 0) * η) := by
              have hnn := CTnorm_nonneg (max T 2) (closedPolydiscR n 8) (N₀Inv - _root_.id)
              linarith
            rw [hTeq] at h1
            exact h1.trans hcn_bd
          · have h1 : CTnorm (max T 2) (closedPolydiscR n 8) (N₀Inv - _root_.id) ≤
                renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K 0) * η) := by
              have hnn := CTnorm_nonneg (max T 2) (closedPolydiscR n 8) (N₀ - _root_.id)
              linarith
            rw [hTeq] at h1
            exact h1.trans hcn_bd
          · rw [hHm_id, Function.id_comp, satisfiesP1_iff (hn := S_pt.n_pos)]
            refine ⟨?_, h_res.2.1.1, hTeq ▸ h_res.2.1.2⟩
            change f₀ (N₀ 0) = 0
            rw [hN₀_adm.map_zero]
            exact h_f0_zero
          · intro j hj1 _ hjl; omega
          · intro k hkp hkl; omega
        · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm0
          by_cases hmp : m ≤ p
          · let f_m : Cn n → ℝ := (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_m
            have hV : IsOpen (H_m ⁻¹' ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R)) :=
              hU_tau.preimage hHm_diff.continuous
            have h0V : (0 : Cn n) ∈ H_m ⁻¹' ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R) := by
              simp [hHm0, h0U_tau]
            have hf_m_cdOn : ContDiffOn ℝ ∞ (cplx f_m)
                (H_m ⁻¹' ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R)) :=
              (sys.smooth_r1.cplx.comp h_tau_cd.contDiffOn fun _ hu => hu).comp
                hHm_hol.contDiff.contDiffOn fun _ hv => hv
            have hf_m_cd : ContDiffAt ℝ (max T 2 + 1 : ℕ) f_m 0 := by
              have h_inf : ContDiffAt ℝ ∞ f_m 0 :=
                ((sys.smooth_r1.comp h_tau_cd.contDiffOn (fun _ hu => hu)).comp
                  hHm_hol.contDiff.contDiffOn (fun _ hv => hv)).contDiffAt (hV.mem_nhds h0V)
              exact h_inf.of_le (by simp)
            have hf_m_P1 : SatisfiesP1 (max T 2) f_m := hTeq.symm ▸ hHm_P1 hm_pos
            have hf_m_P2 : ∀ j : Fin n, 1 ≤ j.val → j < km → SatisfiesP2At (max T 2) j f_m := by
              intro j hj1 hjlt
              have hjlt_m : j.val < m := hjlt
              have hjp : j.val ≤ p := hjlt_m.le.trans hmp
              exact hTeq.symm ▸ hHm_P2 j hj1 hjp hjlt_m
            have hP2_orig := (r1_satisfiesP1_and_P2At hR1 hST sys).2 km hm_pos hmp
            have h_dzdzb_orig : dz km (dzbar km (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) 0 = 1 := hP2_orig.1
            have h_LJ_orig : SatisfiesLJ T km (sys.rSys ⟨0, S_pt.n_pos⟩) := hP2_orig.2
            have hdzdzb_diff : ‖dz km (dzbar km (cplx f_m)) 0 - 1‖ ≤
                renCdiff n T K * (1 + renBarr n T K m) * η := by
              have hev_fm : dzbar km (cplx f_m) =ᶠ[nhds 0] wirt 0 (Pi.single km 1) (cplx f_m) := by
                filter_upwards [hV.mem_nhds h0V] with w hw
                simpa [Catlin.wirtDir_zero] using dzbar_wirt_on km 0 0 hf_m_cdOn hV (by simp) hw
              have h1_fm : dz km (dzbar km (cplx f_m)) 0 =
                  wirt (Pi.single km 1) (Pi.single km 1) (cplx f_m) 0 := by
                rw [dz_congr_of_eventuallyEq hev_fm km]
                simpa using dz_wirt_on km 0 (Pi.single km 1) hf_m_cdOn hV (by simp) h0V
              have h0_R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR (zero_lt_one.trans hR1)
              have hev_r1 : dzbar km (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) =ᶠ[nhds 0]
                  wirt 0 (Pi.single km 1) (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) := by
                filter_upwards [(isOpen_polydiscR R).mem_nhds h0_R] with w hw
                simpa [Catlin.wirtDir_zero] using
                  dzbar_wirt_on km 0 0 sys.smooth_r1.cplx (isOpen_polydiscR R) (by simp) hw
              have h1_r1 : dz km (dzbar km (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) 0 =
                  wirt (Pi.single km 1) (Pi.single km 1) (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) 0 := by
                rw [dz_congr_of_eventuallyEq hev_r1 km]
                simpa using dz_wirt_on km 0 (Pi.single km 1) sys.smooth_r1.cplx (isOpen_polydiscR R)
                  (by simp) h0_R
              rw [h1_fm, ← h_dzdzb_orig, h1_r1]
              refine hHm_comp_diff ⟨0, S_pt.n_pos⟩ (Or.inl rfl) (Pi.single km 1) (Pi.single km 1) ?_
              have hsum1 : midxAbs (Pi.single km 1 : Fin n → ℕ) = 1 := by simp [midxAbs]
              omega
            have hc_diff : |(dz km (dzbar km (cplx f_m)) 0).re - 1| ≤
                renCdiff n T K * (1 + renBarr n T K m) * η := by
              have heq : (dz km (dzbar km (cplx f_m)) 0).re - 1 =
                  ((dz km (dzbar km (cplx f_m)) 0) - 1).re := by simp
              rw [heq]
              exact (Complex.abs_re_le_norm _).trans hdzdzb_diff
            have hη_step_half : renCdiff n T K * (1 + renBarr n T K m) * η ≤ 1 / 2 :=
              hη_step_bound hm_lt_n.le
            have hc_pos : 0 < (dz km (dzbar km (cplx f_m)) 0).re := by
              have habs := abs_le.mp (hc_diff.trans hη_step_half)
              linarith
            have hfull_bd : fullCTnormScalar (max T 2 + 1) ({(0 : Cn n)} : Set (Cn n)) (cplx f_m) ≤
                renMunif n T K := by
              simpa [hTeq] using hHm_full ⟨0, S_pt.n_pos⟩ (Or.inl rfl)
            have hNL := (normalLevi n (max T 2) (by omega)).choose_spec.choose_spec
            have hNL_res := hNL.2.2 (k := km) hm_pos hf_m_cd hf_m_P1 hf_m_P2 hc_pos
            obtain ⟨g, _, _, _, _, _, h_adm, h_jets, _, h_est⟩ := hNL_res
            set c : ℝ := (dz km (dzbar km (cplx f_m)) 0).re
            let N_m : Cn n → Cn n := coordShear km ((Real.sqrt c)⁻¹ : ℂ) g
            let NInv_m : Cn n → Cn n := coordShearInv km ((Real.sqrt c)⁻¹ : ℂ) g
            have hα_eta : ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ max T 2 - 1 →
                (∀ i : Fin n, i ≤ km → α i = 0) →
                ‖wirt α 0 (dzbar km (cplx f_m)) 0‖ ≤ renCdiff n T K * (1 + renBarr n T K m) * η := by
              intro α hα1 hαT hα_zero
              rw [← wirt_single_bar_eq]
              have hαT' : midxAbs α ≤ T - 1 := by rw [← hTeq]; exact hαT
              have h0_orig : wirt α (unitMidx km) (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) 0 = 0 :=
                (satisfiesLJ_iff_unitMidx T km _).mp h_LJ_orig α hα1 hαT' hα_zero
              have hs := hHm_comp_diff ⟨0, S_pt.n_pos⟩ (Or.inl rfl) α (unitMidx km) (by
                have hu : midxAbs (unitMidx km) = 1 := by simp [midxAbs, unitMidx]
                omega)
              simpa [h0_orig] using hs
            have h_cts : CTnorm (max T 2) (closedPolydiscR n 8) (N_m - _root_.id) ≤
                  renCN2 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η) ∧
                CTnorm (max T 2) (closedPolydiscR n 8) (NInv_m - _root_.id) ≤
                  renCN2 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η) :=
              h_est hfull_bd hc_diff hη_step_half hα_eta
            have hcn_bd : renCN2 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η) ≤
                renCNarr n T K m * η := by
              have hc1 : renCN2 n T (renMunif n T K) ≤ renCpert n T K := le_max_right _ _
              have hc2 : renCpert n T K * renCdiff n T K * (1 + renBarr n T K m) ≤ renCNarr n T K m :=
                le_max_right _ _
              have hcd_nn : 0 ≤ renCdiff n T K := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCdiff n T K)
              have h1b : 0 ≤ 1 + renBarr n T K m := by linarith [renBarr_nonneg n T K m]
              calc renCN2 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η)
                  ≤ renCpert n T K * (renCdiff n T K * (1 + renBarr n T K m) * η) := by gcongr
                _ = (renCpert n T K * renCdiff n T K * (1 + renBarr n T K m)) * η := by ring
                _ ≤ renCNarr n T K m * η := by gcongr
            refine ⟨N_m, NInv_m, h_adm.1, h_adm.2.1, h_adm.2.2.1, h_adm.2.2.2,
              fun i z hi => coordShear_apply_ne (Fin.ne_of_val_ne hi) _ g z,
              fun i z hi => coordShearInv_apply_ne (Fin.ne_of_val_ne hi) _ g z,
              ?_, ?_, ?_, ?_, ?_⟩
            · have hct := h_cts.1
              rw [hTeq] at hct
              exact hct.trans hcn_bd
            · have hct := h_cts.2
              rw [hTeq] at hct
              exact hct.trans hcn_bd
            · change SatisfiesP1 T (f_m ∘ N_m)
              have hj1 := h_jets.1
              rw [hTeq] at hj1
              exact hj1
            · intro j hj1 hjp hjlt
              change SatisfiesP2At T j (f_m ∘ N_m)
              have hj2 := h_jets.2 j hj1 (by exact Nat.le_of_lt_succ hjlt)
              rw [hTeq] at hj2
              exact hj2
            · intro k hkp hklt; omega
          · have hpk : p + 1 ≤ m := by omega
            let f_m : Cn n → ℝ := (sys.rSys km ∘ (fun u => u + w₀)) ∘ H_m
            have hV : IsOpen (H_m ⁻¹' ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R)) :=
              hU_tau.preimage hHm_diff.continuous
            have h0V : (0 : Cn n) ∈ H_m ⁻¹' ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R) := by
              simp [hHm0, h0U_tau]
            have hf_m_cdOn : ContDiffOn ℝ ∞ (cplx f_m)
                (H_m ⁻¹' ((fun u : Cn n => u + w₀) ⁻¹' polydiscR n R)) :=
              ((sys.smooth_rk km hpk hm_lt_μ).cplx.comp h_tau_cd.contDiffOn fun _ hu => hu).comp
                hHm_hol.contDiff.contDiffOn fun _ hv => hv
            have hf_m_cd : ContDiffAt ℝ (max T 2 + 1 : ℕ) f_m 0 := by
              have h_inf : ContDiffAt ℝ ∞ f_m 0 :=
                (((sys.smooth_rk km hpk hm_lt_μ).comp h_tau_cd.contDiffOn (fun _ hu => hu)).comp
                  hHm_hol.contDiff.contDiffOn (fun _ hv => hv)).contDiffAt (hV.mem_nhds h0V)
              exact h_inf.of_le (by simp)
            have h_rk_orig := rk_satisfiesPJ hR1 hST sys (k := km) hpk hm_lt_μ
            have hdz1 : dz km (cplx (sys.rSys km)) 0 = 1 := h_rk_orig.1
            have hPJ_orig : SatisfiesPJ T km (sys.rSys km) := h_rk_orig.2
            have hdz_diff : ‖dz km (cplx f_m) 0 - 1‖ ≤
                renCdiff n T K * (1 + renBarr n T K m) * η := by
              have hdz_fm : dz km (cplx f_m) 0 = wirt (Pi.single km 1) 0 (cplx f_m) 0 := by
                simpa [Catlin.wirtDir_zero] using dz_wirt_on km 0 0 hf_m_cdOn hV (by simp) h0V
              have h0_R : (0 : Cn n) ∈ polydiscR n R := zero_mem_polydiscR (zero_lt_one.trans hR1)
              have hdz_orig : dz km (cplx (sys.rSys km)) 0 =
                  wirt (Pi.single km 1) 0 (cplx (sys.rSys km)) 0 := by
                simpa [Catlin.wirtDir_zero] using
                  dz_wirt_on km 0 0 (sys.smooth_rk km hpk hm_lt_μ).cplx (isOpen_polydiscR R)
                    (by simp) h0_R
              rw [hdz_fm, ← hdz1, hdz_orig]
              refine hHm_comp_diff km (Or.inr ⟨hpk, hm_lt_μ⟩) (Pi.single km 1) 0 ?_
              rw [midxAbs_zero, add_zero]
              have hsum1 : midxAbs (Pi.single km 1 : Fin n → ℕ) = 1 := by simp [midxAbs]
              omega
            have hη_step_half : renCdiff n T K * (1 + renBarr n T K m) * η ≤ 1 / 2 :=
              hη_step_bound hm_lt_n.le
            have hdz_ne : dz km (cplx f_m) 0 ≠ 0 := by
              intro h0
              rw [h0, zero_sub, norm_neg, norm_one] at hdz_diff
              linarith
            have hfull_bd : fullCTnormScalar (max T 2) ({(0 : Cn n)} : Set (Cn n)) (cplx f_m) ≤
                renMunif n T K :=
              (fullCTnormScalar_mono_deg (by omega : max T 2 ≤ T + 1) _ _).trans
                (hHm_full km (Or.inr ⟨hpk, hm_lt_μ⟩))
            have hNPJ := (normalPureJet n (max T 2) (by omega)).choose_spec.choose_spec
            have hNPJ_k := hNPJ.2.2 (k := km) hf_m_cd hdz_ne
            obtain ⟨h, ⟨hh_poly, hh_zero, hh_dep, hh_deg, hh_PJ⟩, _⟩ := hNPJ_k.1
            have h_res := hNPJ_k.2 h hh_poly hh_zero hh_dep hh_deg hh_PJ
            let a : ℂ := dz km (cplx f_m) 0
            let N_m : Cn n → Cn n := coordShear km a⁻¹ h
            let NInv_m : Cn n → Cn n := coordShearInv km a⁻¹ h
            have hN_adm : AdmissibleMap km N_m := h_res.1.1
            have hNInv_adm : AdmissibleMap km NInv_m := h_res.1.2.1
            have hα_eta : ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ max T 2 →
                (∀ i : Fin n, i ≤ km → α i = 0) →
                ‖wirt α 0 (cplx f_m) 0‖ ≤ renCdiff n T K * (1 + renBarr n T K m) * η := by
              intro α hα1 hαT hα_zero
              have h0_orig : wirt α 0 (cplx (sys.rSys km)) 0 = 0 :=
                hPJ_orig α hα1 (hTeq ▸ hαT) hα_zero
              have hs := hHm_comp_diff km (Or.inr ⟨hpk, hm_lt_μ⟩) α 0
                (by rw [midxAbs_zero, add_zero, ← hTeq]; exact hαT)
              simpa [h0_orig] using hs
            have hnorm_sum : CTnorm (max T 2) (closedPolydiscR n 8) (N_m - _root_.id) +
                CTnorm (max T 2) (closedPolydiscR n 8) (NInv_m - _root_.id) ≤
                renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η) :=
              h_res.2.2.2 hfull_bd hdz_diff hη_step_half hα_eta
            have hcn_bd : renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η) ≤
                renCNarr n T K m * η := by
              have hc1 : renCN1 n T (renMunif n T K) ≤ renCpert n T K := le_max_left _ _
              have hc2 : renCpert n T K * renCdiff n T K * (1 + renBarr n T K m) ≤ renCNarr n T K m :=
                le_max_right _ _
              have hcd_nn : 0 ≤ renCdiff n T K := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCdiff n T K)
              have h1b : 0 ≤ 1 + renBarr n T K m := by linarith [renBarr_nonneg n T K m]
              calc renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η)
                  ≤ renCpert n T K * (renCdiff n T K * (1 + renBarr n T K m) * η) := by gcongr
                _ = (renCpert n T K * renCdiff n T K * (1 + renBarr n T K m)) * η := by ring
                _ ≤ renCNarr n T K m * η := by gcongr
            have hm_pos' : 1 ≤ m := by omega
            have hshear := (shear T hN_adm).1
            have hf1_cd : ContDiffAt ℝ (T + 1 : ℕ)
                ((sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_m) 0 := by
              have h_inf : ContDiffAt ℝ ∞
                  ((sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_m) 0 :=
                ((sys.smooth_r1.comp h_tau_cd.contDiffOn (fun _ hu => hu)).comp
                  hHm_hol.contDiff.contDiffOn (fun _ hv => hv)).contDiffAt (hV.mem_nhds h0V)
              exact h_inf.of_le (by simp)
            refine ⟨N_m, NInv_m, hN_adm, hNInv_adm, h_res.1.2.2.1, h_res.1.2.2.2.1,
              fun i z hi => coordShear_apply_ne (Fin.ne_of_val_ne hi) a⁻¹ h z,
              fun i z hi => h_res.1.2.2.2.2.2 i z (Fin.ne_of_val_ne hi),
              ?_, ?_, ?_, ?_, ?_⟩
            · have h1 : CTnorm (max T 2) (closedPolydiscR n 8) (N_m - _root_.id) ≤
                  renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η) := by
                have hnn := CTnorm_nonneg (max T 2) (closedPolydiscR n 8) (NInv_m - _root_.id)
                linarith
              rw [hTeq] at h1
              exact h1.trans hcn_bd
            · have h1 : CTnorm (max T 2) (closedPolydiscR n 8) (NInv_m - _root_.id) ≤
                  renCN1 n T (renMunif n T K) * (renCdiff n T K * (1 + renBarr n T K m) * η) := by
                have hnn := CTnorm_nonneg (max T 2) (closedPolydiscR n 8) (N_m - _root_.id)
                linarith
              rw [hTeq] at h1
              exact h1.trans hcn_bd
            · have h0_lt : (⟨0, S_pt.n_pos⟩ : Fin n) < km := hm_pos'
              have hsh0 := hshear ⟨0, S_pt.n_pos⟩ h0_lt
                (f := (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_m)
              have hP1m := (satisfiesP1_iff (hn := S_pt.n_pos) T _).mp (hHm_P1 hm_pos')
              rw [← Function.comp_assoc, satisfiesP1_iff (hn := S_pt.n_pos)]
              refine ⟨by rw [hsh0.2.2.1]; exact hP1m.1, ?_, hsh0.1 hf1_cd hP1m.2.2⟩
              rw [hsh0.2.2.2.1 (hf1_cd.of_le (by exact_mod_cast (by omega : 1 ≤ T + 1))), hP1m.2.1]
            · intro j hj1 hjp hjlt
              have hj_lt_m : j.val < m := by omega
              have hjk : j < km := hj_lt_m
              have hshj := hshear j hjk (f := (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ (fun u => u + w₀)) ∘ H_m)
              have hP2m := hHm_P2 j hj1 hjp hj_lt_m
              rw [← Function.comp_assoc]
              refine ⟨?_, hshj.2.1 hf1_cd hP2m.2⟩
              rw [hshj.2.2.2.2 (hf1_cd.of_le (by exact_mod_cast (by omega : 2 ≤ T + 1))), hP2m.1]
            · intro k hk_p hk_lt
              by_cases hk_eq : k.val = m
              · have hkeq : k = km := Fin.ext hk_eq
                subst hkeq
                rw [← Function.comp_assoc]
                have hres2 := h_res.2.1
                rw [hTeq] at hres2
                exact hres2
              · have hkl : k < km := by change k.val < m; omega
                have hshk := hshear k hkl (f := (sys.rSys k ∘ (fun u => u + w₀)) ∘ H_m)
                have hk_cd : ContDiffAt ℝ (T + 1 : ℕ)
                    ((sys.rSys k ∘ (fun u => u + w₀)) ∘ H_m) 0 := by
                  have hk_μ : k.val < μ := by omega
                  have h_inf : ContDiffAt ℝ ∞ ((sys.rSys k ∘ (fun u => u + w₀)) ∘ H_m) 0 :=
                    (((sys.smooth_rk k hk_p hk_μ).comp h_tau_cd.contDiffOn (fun _ hu => hu)).comp
                      hHm_hol.contDiff.contDiffOn (fun _ hv => hv)).contDiffAt (hV.mem_nhds h0V)
                  exact h_inf.of_le (by simp)
                have hPkm := hHm_PJ k hk_p (by omega)
                rw [← Function.comp_assoc]
                refine ⟨?_, hshk.1 hk_cd hPkm.2⟩
                rw [hshk.2.2.2.1 (hk_cd.of_le (by exact_mod_cast (by omega : 1 ≤ T + 1))), hPkm.1]
      rcases hstep_m with ⟨N_m, NInv_m, hNm_adm, hNIm_adm, hNm_L, hNm_R, hNm_fix, hNIm_fix,
        hNm_CT, hNIm_CT, hP1_next, hP2_next, hPJ_next⟩
      let N_new : Fin (m + 1) → Cn n → Cn n := fun j =>
        if hj : j.val < m then N_part ⟨j.val, hj⟩ else N_m
      let NInv_new : Fin (m + 1) → Cn n → Cn n := fun j =>
        if hj : j.val < m then NInv_part ⟨j.val, hj⟩ else NInv_m
      have h_list_eq : _root_.List.ofFn N_new = _root_.List.ofFn N_part ++ [N_m] := by
        rw [_root_.List.ofFn_succ', _root_.List.concat_eq_append]
        have h1 : (fun i => N_new i.castSucc) = N_part := funext fun j => by
          simp [N_new, j.isLt]
        have h2 : N_new (Fin.last m) = N_m := by
          simp [N_new]
        rw [h1, h2]
      have h_H_next : (_root_.List.ofFn N_new).foldr Function.comp _root_.id = H_m ∘ N_m := by
        rw [h_list_eq, foldr_comp_append]
        rfl
      refine ⟨N_new, NInv_new, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        by_cases hj : j.val < m
        · simpa [N_new, NInv_new, hj] using hN_part ⟨j.val, hj⟩
        · have hjeq : j.val = m := by omega
          have hfin_eq : (⟨j.val, Nat.lt_of_lt_of_le (j.isLt.trans_le hm_succ) sys.hvn⟩ : Fin n) = km :=
            Fin.ext hjeq
          simp only [N_new, NInv_new, hj, ↓reduceDIte]
          rw [hfin_eq]
          refine ⟨hNm_adm, hNIm_adm, hNm_L, hNm_R, ?_, ?_, ?_, ?_⟩
          · intro i z hi; exact hNm_fix i z (hjeq ▸ hi)
          · intro i z hi; exact hNIm_fix i z (hjeq ▸ hi)
          · rw [hjeq]; exact hNm_CT
          · rw [hjeq]; exact hNIm_CT
      · rw [h_H_next]
        have hρ_pos : 0 < ρ_next := by
          dsimp only [ρ_next]
          have : 0 ≤ ((n - (m + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) := by positivity
          linarith
        have hs_mem : (1 / ((n : ℝ) + 1) : ℝ) ∈ Set.Ioc 0 1 := by
          refine ⟨by positivity, ?_⟩
          rw [div_le_one (by positivity)]
          linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have h_step_diff : Differentiable ℂ N_m := hNm_adm.isPolyAutomorphism.1.differentiable
        have hρ_next_le8 : ρ_next ≤ 8 := by
          dsimp only [ρ_next]
          have hle1 : ((n - (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
            have : n - (m + 1) ≤ n := Nat.sub_le _ _
            exact_mod_cast (this.trans (Nat.le_succ n))
          have hdiv1 : ((n - (m + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
            (div_le_one (by positivity)).mpr hle1
          linarith
        have hs_bd : CTnorm T (closedPolydiscR n ρ_next) (N_m - _root_.id) ≤ 1 / ((n : ℝ) + 1) := by
          have h1 : CTnorm T (closedPolydiscR n ρ_next) (N_m - _root_.id) ≤ renCNarr n T K m * η :=
            (CTnorm_mono_set (closedPolydiscR_mono hρ_next_le8) (isCompact_closedPolydiscR 8)
              (h_step_diff.sub differentiable_id)).trans hNm_CT
          have h2 : renCNarr n T K m ≤ renCN n T K := renCNarr_mono n T K hm_lt_n.le
          have h3 : η ≤ 1 / (((n : ℝ) + 1) * renCN n T K) :=
            hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hcn_pos : 0 < renCN n T K := lt_of_lt_of_le zero_lt_one (one_le_renCN n T K)
          calc CTnorm T (closedPolydiscR n ρ_next) (N_m - _root_.id)
              ≤ renCNarr n T K m * η := h1
            _ ≤ renCN n T K * (1 / (((n : ℝ) + 1) * renCN n T K)) := by gcongr
            _ = 1 / ((n : ℝ) + 1) := by
                have hne1 : renCN n T K ≠ 0 := hcn_pos.ne'
                have hne2 : (n : ℝ) + 1 ≠ 0 := by positivity
                field_simp [hne1, hne2]
        have hcomp := ((nearIdComp n T).choose_spec.2 hρ_pos hs_mem hHm_diff h_step_diff h_step_diff hs_bd).2.2.1
        have hρ_sum : ρ_next + 1 / ((n : ℝ) + 1) = ρ_m := by
          dsimp only [ρ_next, ρ_m]
          have hsub_eq : n - m = (n - (m + 1)) + 1 := by omega
          have hcast : ((n - m : ℕ) : ℝ) = ((n - (m + 1) : ℕ) : ℝ) + 1 := by
            exact_mod_cast hsub_eq
          rw [hcast]
          ring
        rw [hρ_sum] at hcomp
        have hN_sub : CTnorm T (closedPolydiscR n ρ_next) (N_m - _root_.id) ≤ renCNarr n T K m * η :=
          (CTnorm_mono_set (closedPolydiscR_mono hρ_next_le8) (isCompact_closedPolydiscR 8)
            (h_step_diff.sub differentiable_id)).trans hNm_CT
        have hCcomp_eq : (nearIdComp n T).choose = renCcomp n T := rfl
        rw [hCcomp_eq] at hcomp
        have hcomp' : CTnorm T (closedPolydiscR n ρ_next) (H_m ∘ N_m - _root_.id) ≤
            renCNarr n T K m * η + renCcomp n T * (renBarr n T K m * η) :=
          hcomp.trans (add_le_add hN_sub (mul_le_mul_of_nonneg_left hHm_bd
            ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCcomp n T))))
        have h_barr_eq : renCNarr n T K m * η + renCcomp n T * (renBarr n T K m * η) =
            renBarr n T K (m + 1) * η := by
          have hdef : renBarr n T K (m + 1) =
              renCNarr n T K m + renCcomp n T * renBarr n T K m := rfl
          rw [hdef]
          ring
        exact hcomp'.trans_eq h_barr_eq
      · intro _
        rw [h_H_next]
        exact hP1_next
      · intro j hj1 hjp hjlt
        rw [h_H_next]
        exact hP2_next j hj1 hjp hjlt
      · intro k hkp hklt
        rw [h_H_next]
        exact hPJ_next k hkp hklt
  obtain ⟨N_step, NInv_step, hN_all, _, hP1, hP2, hPJ⟩ := h_ind μ le_rfl
  have hμ_pos : 1 ≤ μ := Nat.le_trans (Nat.le_add_left 1 p) sys.hpv
  refine ⟨N_step, NInv_step, fun j => ?_, hP1 hμ_pos,
    fun j hj1 hjp => hP2 j hj1 hjp (Nat.lt_of_le_of_lt hjp sys.hpv),
    fun k hkp hkμ => hPJ k hkp hkμ⟩
  have hj := hN_all j
  have hj_le : j.val ≤ n := j.isLt.le.trans sys.hvn
  have hcn_le : renCNarr n T K j.val * η ≤ renCN n T K * η :=
    mul_le_mul_of_nonneg_right (renCNarr_mono n T K hj_le) hw₀_nn
  exact ⟨hj.1, hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2.1, hj.2.2.2.2.2.1,
    hj.2.2.2.2.2.2.1.trans hcn_le, hj.2.2.2.2.2.2.2.trans hcn_le⟩

private theorem renStep9 {n T μ : ℕ} (hμn : μ ≤ n) (K : ConstPackage) {η : ℝ}
    (hw₀_nn : 0 ≤ η) {N_step : Fin μ → Cn n → Cn n}
    (hN_hol : ∀ j : Fin μ, IsHolPolyMap (N_step j))
    (hN_CT : ∀ j : Fin μ, CTnorm T (closedPolydiscR n 8) (N_step j - _root_.id) ≤ renCN n T K * η)
    (h_one : (n : ℝ) * renCcomp n T * renCN n T K * η ≤ 1) :
    ∀ (k : ℕ), k ≤ μ →
      let Θ_k := ((_root_.List.ofFn N_step).drop k).foldr Function.comp _root_.id
      CTnorm T (closedPolydiscR n 4) (Θ_k - _root_.id) ≤
        ((μ - k : ℕ) : ℝ) * renCcomp n T * renCN n T K * η := by
  have key : ∀ (d k : ℕ), k ≤ μ → μ - k = d →
      CTnorm T (closedPolydiscR n 4)
        (((_root_.List.ofFn N_step).drop k).foldr Function.comp _root_.id - _root_.id) ≤
        (d : ℝ) * renCcomp n T * renCN n T K * η := by
    intro d
    induction d with
    | zero =>
      intro k hk hd
      have hkμ : μ ≤ k := by omega
      have hlen : (_root_.List.ofFn N_step).length ≤ k := by simpa using hkμ
      rw [_root_.List.drop_of_length_le hlen, _root_.List.foldr_nil, sub_self, ctnorm_zero]
      simp only [Nat.cast_zero, zero_mul, le_rfl]
    | succ d ih =>
      intro k hk hd
      have hk_lt : k < μ := by omega
      let Θ_next := ((_root_.List.ofFn N_step).drop (k + 1)).foldr Function.comp _root_.id
      have hΘ_next_hol : IsHolPolyMap Θ_next := list_foldr_comp_holPoly _ fun G hG => by
        have hmem := _root_.List.mem_of_mem_drop hG
        rw [_root_.List.mem_ofFn] at hmem
        rcases hmem with ⟨j, rfl⟩
        exact hN_hol j
      have hΘ_next_diff : Differentiable ℂ Θ_next := hΘ_next_hol.differentiable
      have h_next_bd : CTnorm T (closedPolydiscR n 4) (Θ_next - _root_.id) ≤
          (d : ℝ) * renCcomp n T * renCN n T K * η := ih (k + 1) (by omega) (by omega)
      have hN_k_diff : Differentiable ℂ (N_step ⟨k, hk_lt⟩) := (hN_hol ⟨k, hk_lt⟩).differentiable
      have hd_le_n : d ≤ n := by omega
      have h_next_one : CTnorm T (closedPolydiscR n 4) (Θ_next - _root_.id) ≤ 1 := by
        have hc := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCcomp n T)
        have hcn := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCN n T K)
        have hd_real : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
        have hmul : (d : ℝ) * renCcomp n T * renCN n T K * η ≤
            (n : ℝ) * renCcomp n T * renCN n T K * η := by gcongr
        exact h_next_bd.trans (hmul.trans h_one)
      have hcomp := ((nearIdComp n T).choose_spec.2 (by norm_num : (0 : ℝ) < 4) ⟨by norm_num, le_rfl⟩
        hN_k_diff hΘ_next_diff hΘ_next_diff h_next_one).2.2.1
      have h58 : (4 : ℝ) + 1 ≤ 8 := by norm_num
      have hN_k_5 : CTnorm T (closedPolydiscR n (4 + 1)) (N_step ⟨k, hk_lt⟩ - _root_.id) ≤
          renCN n T K * η :=
        (CTnorm_mono_set (closedPolydiscR_mono h58) (isCompact_closedPolydiscR 8)
          (hN_k_diff.sub differentiable_id)).trans (hN_CT ⟨k, hk_lt⟩)
      have hCcomp_eq : (nearIdComp n T).choose = renCcomp n T := rfl
      rw [hCcomp_eq] at hcomp
      rw [list_drop_eq_cons_ofFn N_step k hk_lt, _root_.List.foldr_cons]
      change CTnorm T (closedPolydiscR n 4) (N_step ⟨k, hk_lt⟩ ∘ Θ_next - _root_.id) ≤ _
      calc CTnorm T (closedPolydiscR n 4) (N_step ⟨k, hk_lt⟩ ∘ Θ_next - _root_.id)
          ≤ CTnorm T (closedPolydiscR n 4) (Θ_next - _root_.id) +
              renCcomp n T * CTnorm T (closedPolydiscR n (4 + 1)) (N_step ⟨k, hk_lt⟩ - _root_.id) := hcomp
        _ ≤ (d : ℝ) * renCcomp n T * renCN n T K * η + renCcomp n T * (renCN n T K * η) :=
            add_le_add h_next_bd (mul_le_mul_of_nonneg_left hN_k_5
              ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCcomp n T)))
        _ = ((d + 1 : ℕ) : ℝ) * renCcomp n T * renCN n T K * η := by push_cast; ring
  intro k hk
  exact key (μ - k) k hk rfl

private theorem renStep12_inv {n T μ : ℕ} (hμn : μ ≤ n) (K : ConstPackage) {η : ℝ}
    (hw₀_nn : 0 ≤ η) {NInv_step : Fin μ → Cn n → Cn n}
    (hNI_hol : ∀ j : Fin μ, IsHolPolyMap (NInv_step j))
    (hNI_CT : ∀ j : Fin μ, CTnorm T (closedPolydiscR n 8) (NInv_step j - _root_.id) ≤ renCN n T K * η)
    (h_one : (n : ℝ) * renCcomp n T * renCN n T K * η ≤ 1) :
    CTnorm T (closedPolydiscR n 5)
      ((_root_.List.ofFn NInv_step).reverse.foldr Function.comp _root_.id - _root_.id) ≤
      (n : ℝ) * renCcomp n T * renCN n T K * η := by
  have h_ind_inv : ∀ (m : ℕ), m ≤ μ →
      let G_m := ((_root_.List.ofFn NInv_step).take m).reverse.foldr Function.comp _root_.id
      CTnorm T (closedPolydiscR n 5) (G_m - _root_.id) ≤
        (m : ℝ) * renCcomp n T * renCN n T K * η := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [_root_.List.take_zero, _root_.List.reverse_nil, _root_.List.foldr_nil,
        sub_self, Nat.cast_zero, zero_mul, ctnorm_zero, le_rfl]
    | succ m ih =>
      intro hm_succ
      let G_m := ((_root_.List.ofFn NInv_step).take m).reverse.foldr Function.comp _root_.id
      have hm_le : m ≤ μ := Nat.le_of_succ_le hm_succ
      have hm_lt : m < μ := hm_succ
      have hm_lt_n : m < n := Nat.lt_of_lt_of_le hm_lt hμn
      have hGm_hol : IsHolPolyMap G_m := list_foldr_comp_holPoly _ fun G hG => by
        rw [_root_.List.mem_reverse] at hG
        have hmem := _root_.List.mem_of_mem_take hG
        rw [_root_.List.mem_ofFn] at hmem
        rcases hmem with ⟨j, rfl⟩
        exact hNI_hol j
      have hGm_diff : Differentiable ℂ G_m := hGm_hol.differentiable
      have hGm_bd : CTnorm T (closedPolydiscR n 5) (G_m - _root_.id) ≤
          (m : ℝ) * renCcomp n T * renCN n T K * η := ih hm_le
      have hGm_one : CTnorm T (closedPolydiscR n 5) (G_m - _root_.id) ≤ 1 := by
        have hc := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCcomp n T)
        have hcn := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCN n T K)
        have hm_real : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm_lt_n.le
        have hmul : (m : ℝ) * renCcomp n T * renCN n T K * η ≤
            (n : ℝ) * renCcomp n T * renCN n T K * η := by gcongr
        exact hGm_bd.trans (hmul.trans h_one)
      have hNIm_diff : Differentiable ℂ (NInv_step ⟨m, hm_lt⟩) := (hNI_hol ⟨m, hm_lt⟩).differentiable
      have hcomp := ((nearIdComp n T).choose_spec.2 (by norm_num : (0 : ℝ) < 5) ⟨by norm_num, le_rfl⟩
        hNIm_diff hGm_diff hGm_diff hGm_one).2.2.1
      have h68 : (5 : ℝ) + 1 ≤ 8 := by norm_num
      have hNIm_6 : CTnorm T (closedPolydiscR n (5 + 1)) (NInv_step ⟨m, hm_lt⟩ - _root_.id) ≤
          renCN n T K * η :=
        (CTnorm_mono_set (closedPolydiscR_mono h68) (isCompact_closedPolydiscR 8)
          (hNIm_diff.sub differentiable_id)).trans (hNI_CT ⟨m, hm_lt⟩)
      have hCcomp_eq : (nearIdComp n T).choose = renCcomp n T := rfl
      rw [hCcomp_eq] at hcomp
      have h_next_eq : ((_root_.List.ofFn NInv_step).take (m + 1)).reverse.foldr Function.comp _root_.id =
          NInv_step ⟨m, hm_lt⟩ ∘ G_m := by
        rw [list_take_succ_ofFn NInv_step m hm_lt, _root_.List.reverse_append,
          _root_.List.reverse_singleton, _root_.List.singleton_append, _root_.List.foldr_cons]
      rw [h_next_eq]
      calc CTnorm T (closedPolydiscR n 5) (NInv_step ⟨m, hm_lt⟩ ∘ G_m - _root_.id)
          ≤ CTnorm T (closedPolydiscR n 5) (G_m - _root_.id) +
              renCcomp n T * CTnorm T (closedPolydiscR n (5 + 1)) (NInv_step ⟨m, hm_lt⟩ - _root_.id) := hcomp
        _ ≤ (m : ℝ) * renCcomp n T * renCN n T K * η + renCcomp n T * (renCN n T K * η) :=
            add_le_add hGm_bd (mul_le_mul_of_nonneg_left hNIm_6
              ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCcomp n T)))
        _ = ((m + 1 : ℕ) : ℝ) * renCcomp n T * renCN n T K * η := by push_cast; ring
  have hμ := h_ind_inv μ le_rfl
  have htake : (_root_.List.ofFn NInv_step).take μ = _root_.List.ofFn NInv_step :=
    _root_.List.take_of_length_le (by simp)
  rw [htake] at hμ
  have hμn_real : (μ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hμn
  have hc := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCcomp n T)
  have hcn := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCN n T K)
  exact hμ.trans (by gcongr)

private theorem renStep4 {n T : ℕ} (K : ConstPackage) {R R' η : ℝ}
    (hR2 : R ≤ 2) (hw₀_nn : 0 ≤ η) (hR'R : R' ≤ R - renCren n T K * η)
    {Θ : Cn n → Cn n} (hΘ_diff : Differentiable ℂ Θ)
    (hΘ_ct : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ renCren n T K * η) :
    Set.MapsTo Θ (polydiscR n R') (polydiscR n R) ∧
    Set.MapsTo Θ (closedPolydiscR n R') (closedPolydiscR n R) := by
  have hcr_nn : 0 ≤ renCren n T K * η :=
    mul_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (one_le_renCren n T K)) hw₀_nn
  have hR'4 : R' ≤ 4 := by linarith
  have hdisp : ∀ z ∈ closedPolydiscR n 4, supNorm (Θ z - z) ≤ renCren n T K * η := fun z hz4 =>
    (supNorm_sub_id_le_CTnorm_closedPolydiscR T hΘ_diff.continuous hz4).1.trans hΘ_ct
  refine ⟨fun z hz j => ?_, fun z hz j => ?_⟩
  · have hz4 : z ∈ closedPolydiscR n 4 := fun i => (hz i).le.trans hR'4
    have hsub_j : ‖Θ z j - z j‖ ≤ renCren n T K * η :=
      (Catlin.Cited.norm_coord_le_cnSupNorm (Θ z - z) j).trans (hdisp z hz4)
    have htri : ‖Θ z j‖ ≤ ‖Θ z j - z j‖ + ‖z j‖ := by
      have := norm_add_le (Θ z j - z j) (z j)
      rwa [sub_add_cancel] at this
    have hzj : ‖z j‖ < R' := hz j
    linarith
  · have hz4 : z ∈ closedPolydiscR n 4 := closedPolydiscR_mono hR'4 hz
    have hsub_j : ‖Θ z j - z j‖ ≤ renCren n T K * η :=
      (Catlin.Cited.norm_coord_le_cnSupNorm (Θ z - z) j).trans (hdisp z hz4)
    have htri : ‖Θ z j‖ ≤ ‖Θ z j - z j‖ + ‖z j‖ := by
      have := norm_add_le (Θ z j - z j) (z j)
      rwa [sub_add_cancel] at this
    have hzj : ‖z j‖ ≤ R' := hz j
    linarith

private theorem midxAbs_single_one {n : ℕ} (j : Fin n) :
    midxAbs (Pi.single j 1 : Fin n → ℕ) = 1 := by
  simp [midxAbs]

private theorem midxAbs_add_single_one {n : ℕ} (u : Fin n → ℕ) (j : Fin n) :
    midxAbs (u + Pi.single j 1) = midxAbs u + 1 := by
  simp [midxAbs, Finset.sum_add_distrib]

private theorem midxAbs_eq_zero_iff {n : ℕ} {α : Fin n → ℕ} (h : midxAbs α = 0) : α = 0 :=
  funext fun s => Nat.eq_zero_of_le_zero (by
    have hle := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    change α s ≤ midxAbs α at hle
    omega)

private theorem renHolJacMatrix_comp {n : ℕ} {F G : Cn n → Cn n} {z : Cn n}
    (hF : DifferentiableAt ℂ F (G z)) (hG : DifferentiableAt ℂ G z) :
    Catlin.holJacMatrix (F ∘ G) z =
      Catlin.holJacMatrix F (G z) * Catlin.holJacMatrix G z := by
  rw [← clmMatrix_fderiv_eq_holJacMatrix (hF.comp z hG),
    fderiv_comp z hF hG, clmMatrix_comp,
    clmMatrix_fderiv_eq_holJacMatrix hF, clmMatrix_fderiv_eq_holJacMatrix hG]

private theorem ren_one_sub_pow_ge (n : ℕ) {δ : ℝ} (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hnδ : (n : ℝ) * δ ≤ 1 / 2) :
    (1 : ℝ) / 2 ≤ (1 - δ) ^ n := by
  have key : ∀ k : ℕ, 1 - (k : ℝ) * δ ≤ (1 - δ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have h1 : 0 ≤ 1 - δ := by linarith
      have h2 : 0 ≤ (k : ℝ) * δ ^ 2 := by positivity
      have hmul : (1 - (k : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ k * (1 - δ) :=
        mul_le_mul_of_nonneg_right ih h1
      have hid : 1 - ((k + 1 : ℕ) : ℝ) * δ = (1 - (k : ℝ) * δ) * (1 - δ) - (k : ℝ) * δ ^ 2 := by
        push_cast; ring
      linarith
  exact (by linarith : (1 : ℝ) / 2 ≤ 1 - (n : ℝ) * δ).trans (key n)

private theorem ren_one_add_pow_le (n : ℕ) :
    ∀ k : ℕ, k ≤ n → (1 + 1 / (2 * ((n : ℝ) + 1))) ^ k ≤ 1 + (k : ℝ) / ((n : ℝ) + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have ihk := ih hk_le
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep_pos : 0 ≤ 1 + 1 / (2 * ((n : ℝ) + 1)) := by positivity
    rw [pow_succ]
    have hmul : (1 + 1 / (2 * ((n : ℝ) + 1))) ^ k * (1 + 1 / (2 * ((n : ℝ) + 1))) ≤
        (1 + (k : ℝ) / ((n : ℝ) + 1)) * (1 + 1 / (2 * ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_right ihk hstep_pos
    have hk_real : (k : ℝ) ≤ (n : ℝ) + 1 := by
      have : k ≤ n + 1 := hk_le.trans (Nat.le_succ n)
      exact_mod_cast this
    have hrem : (k : ℝ) / (2 * ((n : ℝ) + 1) ^ 2) ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have hexp : (1 + (k : ℝ) / ((n : ℝ) + 1)) * (1 + 1 / (2 * ((n : ℝ) + 1))) =
        1 + (2 * (k : ℝ) + 1) / (2 * ((n : ℝ) + 1)) + (k : ℝ) / (2 * ((n : ℝ) + 1) ^ 2) := by
      field_simp [hn1_pos.ne']
      ring
    have hrhs : 1 + ((k + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) =
        1 + (2 * (k : ℝ) + 1) / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := by
      push_cast
      field_simp [hn1_pos.ne']
      ring
    linarith

private theorem ren_sys_M_pos {n : ℕ} {S_pt : StandingData n} {K : ConstPackage}
    {R : ℝ} {p μ : ℕ} (sys : Tracked R S_pt K p μ) (j : Fin n) :
    0 < sys.M j := by
  have h0 : 0 < sys.M ⟨0, S_pt.n_pos⟩ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (S_pt.delta_pos _) _) sys.cl_iii_a.1
  have hle : (⟨0, S_pt.n_pos⟩ : Fin n) ≤ j := Nat.zero_le j.val
  have hc := sys.cl_iii_c ⟨0, S_pt.n_pos⟩ j hle
  have hpos : 0 < K.B.C_ord * sys.M j := lt_of_lt_of_le h0 hc
  exact (mul_pos_iff_of_pos_left K.B.C_ord_pos).mp hpos

private theorem ren_norm_finset_prod_sub_le {ι : Type*} (s : Finset ι)
    (a b : ι → ℂ) {M δ : ℝ} (hM1 : 1 ≤ M) (hδ : 0 ≤ δ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ M) (hb : ∀ i ∈ s, ‖b i‖ ≤ M)
    (hd : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤ (s.card : ℝ) * M ^ s.card * δ := by
  classical
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    have hax := ha x (Finset.mem_insert_self x s)
    have hdx := hd x (Finset.mem_insert_self x s)
    have hpb : ‖∏ i ∈ s, b i‖ ≤ M ^ s.card := by
      calc ‖∏ i ∈ s, b i‖ ≤ ∏ i ∈ s, ‖b i‖ := Finset.norm_prod_le s b
        _ ≤ ∏ _i ∈ s, M := by
            gcongr with i hi
            exact hb i (Finset.mem_insert_of_mem hi)
        _ = M ^ s.card := by simp
    have hih := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
      (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => hd i (Finset.mem_insert_of_mem hi))
    have hsplit : a x * ∏ i ∈ s, a i - b x * ∏ i ∈ s, b i =
        (a x - b x) * ∏ i ∈ s, b i + a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [hsplit]
    have hpow_le : M ^ s.card ≤ M ^ (s.card + 1) := by
      rw [pow_succ']
      exact le_mul_of_one_le_left (pow_nonneg hM0 _) hM1
    have h1 : ‖(a x - b x) * ∏ i ∈ s, b i‖ ≤ M ^ (s.card + 1) * δ := by
      rw [norm_mul]
      calc ‖a x - b x‖ * ‖∏ i ∈ s, b i‖ ≤ δ * M ^ s.card :=
            mul_le_mul hdx hpb (norm_nonneg _) hδ
        _ ≤ δ * M ^ (s.card + 1) := mul_le_mul_of_nonneg_left hpow_le hδ
        _ = M ^ (s.card + 1) * δ := mul_comm _ _
    have h2 : ‖a x * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖ ≤ (s.card : ℝ) * M ^ (s.card + 1) * δ := by
      rw [norm_mul]
      calc ‖a x‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖
          ≤ M * ((s.card : ℝ) * M ^ s.card * δ) := mul_le_mul hax hih (norm_nonneg _) hM0
        _ = (s.card : ℝ) * M ^ (s.card + 1) * δ := by rw [pow_succ']; ring
    have htri := (norm_add_le _ _).trans (add_le_add h1 h2)
    have hrhs : M ^ (s.card + 1) * δ + (s.card : ℝ) * M ^ (s.card + 1) * δ =
        ((s.card + 1 : ℕ) : ℝ) * M ^ (s.card + 1) * δ := by
      push_cast; ring
    exact htri.trans_eq hrhs

private theorem ren_wirt_hol_antihol_zero {n : ℕ} {g : Cn n → ℂ} (hg : Differentiable ℂ g)
    (μ : Fin n → ℕ) {ν : Fin n → ℕ} (hν : ν ≠ 0) (x : Cn n) :
    wirt μ ν g x = 0 :=
  Catlin.Cited.faaDiBruno_holomorphic_zero isOpen_univ isOpen_univ
    differentiable_id.differentiableOn (Set.mapsTo_univ _ _) hg.differentiableOn μ hν (Set.mem_univ x)

private theorem ren_dz_sub_coord {n : ℕ} {G : Cn n → Cn n} (hG_diff : Differentiable ℂ G)
    (j k : Fin n) (z : Cn n) :
    dz j (fun w => G w k - w k) z = dz j (fun w => G w k) z - (if k = j then 1 else 0) := by
  have hG_sub_diff : Differentiable ℂ (G - (_root_.id : Cn n → Cn n)) := hG_diff.sub differentiable_id
  have hcd1 : ContDiffOn ℝ ∞ (fun w : Cn n => G w k - w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.comp hG_sub_diff).differentiableOn.contDiffOn_real
      isOpen_univ le_rfl
  have hcd2 : ContDiffOn ℝ ∞ (fun w : Cn n => w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
  have hcdG : ContDiffOn ℝ ∞ (fun w : Cn n => G w k) Set.univ :=
    ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.comp hG_diff).differentiableOn.contDiffOn_real
      isOpen_univ le_rfl
  have hsum_fn : (fun w : Cn n => G w k) = (fun w => G w k - w k) + (fun w => w k) :=
    funext fun w => by simp [sub_add_cancel]
  have hw1 : dz j (fun w => G w k - w k) z =
      wirt (Pi.single j 1) 0 (fun w => G w k - w k) z := by
    simpa using dz_wirt_on j 0 0 hcd1 isOpen_univ (by simp) (Set.mem_univ z)
  have hwG : dz j (fun w => G w k) z = wirt (Pi.single j 1) 0 (fun w => G w k) z := by
    simpa using dz_wirt_on j 0 0 hcdG isOpen_univ (by simp) (Set.mem_univ z)
  rw [hw1, hwG, hsum_fn, wirt_add_on (Pi.single j 1) 0 hcd1 hcd2 isOpen_univ (by simp) (Set.mem_univ z),
    wirt_coord_eq]
  have hne : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := fun h => by
    have := congrFun h j; simp at this
  have hsingle : (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ↔ k = j := by
    constructor
    · intro h
      by_contra hkj
      have := congrFun h j
      simp [Pi.single_eq_of_ne (Ne.symm hkj)] at this
    · rintro rfl; rfl
  simp [hne, hsingle]

private theorem renStep5 {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n}
    (hT3 : 3 ≤ T) {R R' η : ℝ} (hR2 : R ≤ 2) (_hR'1 : 1 ≤ R') (hR'R : R' ≤ R - renCren n T K * η)
    (hw₀_nn : 0 ≤ η) (hη_le : η ≤ renEtaRen n T K)
    {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {Θ : Cn n → Cn n} (hΘ_diff : Differentiable ℂ Θ) (hΘ_UT : IsUpperTriangularMap Θ)
    (hΘ_ct : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ renCren n T K * η)
    (h_maps : Set.MapsTo Θ (polydiscR n R') (polydiscR n R)) :
    (∀ (i j : Fin n), ∀ z ∈ polydiscR n R',
      ‖dz j (fun w => (sys.ψ ∘ Θ) w i) z‖ ≤ (renFren n K).B.C_iii * sys.M j) ∧
    (∀ z ∈ polydiscR n R',
      (renFren n K).B.c_iii * (∏ j : Fin n, sys.M j) ≤
        ‖(Catlin.holJacMatrix (sys.ψ ∘ Θ) z).det‖ ∧
      ‖(Catlin.holJacMatrix (sys.ψ ∘ Θ) z).det‖ ≤
        (renFren n K).B.C_iii * (∏ j : Fin n, sys.M j)) := by
  have hcr_nn : 0 ≤ renCren n T K * η :=
    mul_nonneg (zero_le_one.trans (one_le_renCren n T K)) hw₀_nn
  have hR'4 : R' ≤ 4 := by linarith
  have hΘ_sub_diff : Differentiable ℂ (Θ - (_root_.id : Cn n → Cn n)) := hΘ_diff.sub differentiable_id
  let δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hδ0 : 0 ≤ δ := by positivity
  have hCren_bd : renCren n T K * η ≤ δ := by
    have hcr_pos : 0 < renCren n T K := lt_of_lt_of_le zero_lt_one (one_le_renCren n T K)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hη_bd : η ≤ 1 / (2 * ((n : ℝ) + 1) * renCren n T K) :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    calc renCren n T K * η
        ≤ renCren n T K * (1 / (2 * ((n : ℝ) + 1) * renCren n T K)) := by gcongr
      _ = δ := by
          dsimp only [δ]
          field_simp [hcr_pos.ne', hn1_pos.ne']
  have hδ1 : δ ≤ 1 := by
    dsimp only [δ]
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hnδ : (n : ℝ) * δ ≤ 1 / 2 := by
    dsimp only [δ]
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hΘ_entry_diff : ∀ z ∈ polydiscR n R', ∀ k j : Fin n,
      ‖dz j (fun w => Θ w k) z - (if k = j then 1 else 0)‖ ≤ δ := by
    intro z hz k j
    have hz4 : z ∈ closedPolydiscR n 4 := fun s => (hz s).le.trans hR'4
    have hsub := norm_wirt_le_CTnorm (T := T) (isCompact_closedPolydiscR 4) hΘ_sub_diff (i := k)
      (ν := Pi.single j 1) (by rw [midxAbs_single_one]; omega) hz4
    have hw_cd : ContDiffOn ℝ ∞ (fun w : Cn n => (Θ - (_root_.id : Cn n → Cn n)) w k) Set.univ :=
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.comp hΘ_sub_diff).differentiableOn.contDiffOn_real
        isOpen_univ le_rfl
    have hdw : dz j (fun w => (Θ - (_root_.id : Cn n → Cn n)) w k) z =
        wirt (Pi.single j 1) 0 (fun w => (Θ - (_root_.id : Cn n → Cn n)) w k) z := by
      simpa using dz_wirt_on j 0 0 hw_cd isOpen_univ (by simp) (Set.mem_univ z)
    change ‖dz j (fun w => Θ w k) z - (if k = j then 1 else 0)‖ ≤ δ
    rw [← ren_dz_sub_coord hΘ_diff j k z]
    change ‖dz j (fun w => (Θ - (_root_.id : Cn n → Cn n)) w k) z‖ ≤ δ
    rw [hdw]
    exact (hsub.trans hΘ_ct).trans hCren_bd
  refine ⟨fun i j z hz => ?_, fun z hz => ?_⟩
  · have hjac := renHolJacMatrix_comp (sys.cl_ii_hol_ψ (Θ z)) (hΘ_diff z)
    have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) hjac
    rw [Catlin.holJacMatrix_apply, Matrix.mul_apply] at hij
    rw [hij]
    have hMj_pos : 0 < sys.M j := ren_sys_M_pos sys j
    have hterm : ∀ k : Fin n,
        ‖Catlin.holJacMatrix sys.ψ (Θ z) i k * Catlin.holJacMatrix Θ z k j‖ ≤
          K.B.C_iii * K.B.C_ord * sys.M j * ((if k = j then 1 else 0) + δ) := by
      intro k
      rw [Catlin.holJacMatrix_apply, Catlin.holJacMatrix_apply, norm_mul]
      by_cases hjk : j < k
      · have h0 : dz j (fun w => Θ w k) z = 0 := (hΘ_UT k).dz_zero_of_lt hjk z
        rw [h0, norm_zero, mul_zero]
        have hc3 := K.B.C_iii_pos.le
        have hcord := K.B.C_ord_pos.le
        have hif : (0 : ℝ) ≤ (if k = j then 1 else 0) + δ := by positivity
        exact mul_nonneg (mul_nonneg (mul_nonneg hc3 hcord) hMj_pos.le) hif
      · have hkj : k ≤ j := not_lt.mp hjk
        have hψ_bd : ‖dz k (fun w => sys.ψ w i) (Θ z)‖ ≤ K.B.C_iii * sys.M k :=
          sys.cl_iii_d i k (Θ z) (h_maps hz)
        have hMk : sys.M k ≤ K.B.C_ord * sys.M j := sys.cl_iii_c k j hkj
        have hψ_bd' : ‖dz k (fun w => sys.ψ w i) (Θ z)‖ ≤ K.B.C_iii * K.B.C_ord * sys.M j :=
          hψ_bd.trans (by
            have hc3 := K.B.C_iii_pos.le
            calc K.B.C_iii * sys.M k ≤ K.B.C_iii * (K.B.C_ord * sys.M j) :=
                  mul_le_mul_of_nonneg_left hMk hc3
              _ = K.B.C_iii * K.B.C_ord * sys.M j := by ring)
        have hΘ_bd : ‖dz j (fun w => Θ w k) z‖ ≤ (if k = j then 1 else 0) + δ := by
          have hd := hΘ_entry_diff z hz k j
          have htri := norm_add_le (dz j (fun w => Θ w k) z - (if k = j then (1 : ℂ) else 0))
            (if k = j then (1 : ℂ) else 0)
          rw [sub_add_cancel] at htri
          have hnorm_if : ‖if k = j then (1 : ℂ) else 0‖ = if k = j then 1 else 0 := by
            split_ifs <;> simp
          linarith
        exact mul_le_mul hψ_bd' hΘ_bd (norm_nonneg _)
          (mul_nonneg (mul_nonneg K.B.C_iii_pos.le K.B.C_ord_pos.le) hMj_pos.le)
    calc ‖∑ k : Fin n, Catlin.holJacMatrix sys.ψ (Θ z) i k * Catlin.holJacMatrix Θ z k j‖
        ≤ ∑ k : Fin n, ‖Catlin.holJacMatrix sys.ψ (Θ z) i k * Catlin.holJacMatrix Θ z k j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k : Fin n, K.B.C_iii * K.B.C_ord * sys.M j * ((if k = j then 1 else 0) + δ) :=
          Finset.sum_le_sum fun k _ => hterm k
      _ = K.B.C_iii * K.B.C_ord * sys.M j * (∑ k : Fin n, ((if k = j then (1 : ℝ) else 0) + δ)) := by
          rw [← Finset.mul_sum]
      _ = K.B.C_iii * K.B.C_ord * sys.M j * (1 + (n : ℝ) * δ) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j (fun _ => (1 : ℝ)),
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp
      _ ≤ K.B.C_iii * K.B.C_ord * sys.M j * 2 := by
          have h12 : 1 + (n : ℝ) * δ ≤ 2 := by linarith
          exact mul_le_mul_of_nonneg_left h12
            (mul_nonneg (mul_nonneg K.B.C_iii_pos.le K.B.C_ord_pos.le) hMj_pos.le)
      _ ≤ 2 * (n : ℝ) * K.B.C_iii * K.B.C_ord * sys.M j := by
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S_pt.n_pos
          have hc3 := K.B.C_iii_pos.le
          have hcord := K.B.C_ord_pos.le
          have : 2 * K.B.C_iii * K.B.C_ord * sys.M j ≤ 2 * (n : ℝ) * K.B.C_iii * K.B.C_ord * sys.M j := by
            nlinarith [mul_nonneg (mul_nonneg hc3 hcord) hMj_pos.le]
          linarith
      _ ≤ (renFren n K).B.C_iii * sys.M j := by
          have : 2 * (n : ℝ) * K.B.C_iii * K.B.C_ord ≤ (renFren n K).B.C_iii := le_max_right _ _
          exact mul_le_mul_of_nonneg_right this hMj_pos.le
  · have hjac := renHolJacMatrix_comp (sys.cl_ii_hol_ψ (Θ z)) (hΘ_diff z)
    rw [hjac, Matrix.det_mul, norm_mul]
    have hUT_mat : (Catlin.holJacMatrix Θ z).IsUpperTriangular := by
      intro k j hjk
      rw [Catlin.holJacMatrix_apply]
      exact (hΘ_UT k).dz_zero_of_lt hjk z
    have hdet_Θ : (Catlin.holJacMatrix Θ z).det = ∏ i : Fin n, dz i (fun w => Θ w i) z := by
      rw [Matrix.det_of_isUpperTriangular hUT_mat]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Catlin.holJacMatrix_apply]
    have hdiag_lo : ∀ i : Fin n, 1 - δ ≤ ‖dz i (fun w => Θ w i) z‖ := fun i => by
      have hd := hΘ_entry_diff z hz i i
      simp only [↓reduceIte] at hd
      have htri := norm_add_le (dz i (fun w => Θ w i) z) (1 - dz i (fun w => Θ w i) z)
      have heq : dz i (fun w => Θ w i) z + (1 - dz i (fun w => Θ w i) z) = 1 := by ring
      rw [heq, norm_one] at htri
      have hneg : ‖1 - dz i (fun w => Θ w i) z‖ = ‖dz i (fun w => Θ w i) z - 1‖ := norm_sub_rev _ _
      linarith
    have hdiag_hi : ∀ i : Fin n, ‖dz i (fun w => Θ w i) z‖ ≤ 1 + δ := fun i => by
      have hd := hΘ_entry_diff z hz i i
      simp only [↓reduceIte] at hd
      have htri := norm_add_le (dz i (fun w => Θ w i) z - 1) 1
      rw [sub_add_cancel, norm_one] at htri
      linarith
    have hΘ_lo : (1 : ℝ) / 2 ≤ ‖(Catlin.holJacMatrix Θ z).det‖ := by
      rw [hdet_Θ, Complex.norm_prod]
      have hprod : (1 - δ) ^ n ≤ ∏ i : Fin n, ‖dz i (fun w => Θ w i) z‖ := by
        calc (1 - δ) ^ n = ∏ _i : Fin n, (1 - δ) := by simp
          _ ≤ ∏ i : Fin n, ‖dz i (fun w => Θ w i) z‖ := by
              have h1δ : 0 ≤ 1 - δ := by linarith
              gcongr with i
              exact hdiag_lo i
      exact (ren_one_sub_pow_ge n hδ0 hδ1 hnδ).trans hprod
    have hΘ_hi : ‖(Catlin.holJacMatrix Θ z).det‖ ≤ 2 := by
      rw [hdet_Θ, Complex.norm_prod]
      have hprod : ∏ i : Fin n, ‖dz i (fun w => Θ w i) z‖ ≤ (1 + δ) ^ n := by
        calc ∏ i : Fin n, ‖dz i (fun w => Θ w i) z‖ ≤ ∏ _i : Fin n, (1 + δ) := by
              gcongr with i
              exact hdiag_hi i
          _ = (1 + δ) ^ n := by simp
      have hpow2 : (1 + δ) ^ n ≤ 1 + (n : ℝ) / ((n : ℝ) + 1) := by
        simpa [δ] using ren_one_add_pow_le n n le_rfl
      have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hndiv : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1).mpr (by linarith)
      linarith
    have hψ_e := sys.cl_iii_e (Θ z) (h_maps hz)
    have hM_prod_nn : 0 ≤ ∏ j : Fin n, sys.M j :=
      Finset.prod_nonneg fun j _ => (ren_sys_M_pos sys j).le
    refine ⟨?_, ?_⟩
    · have hc3_nn : 0 ≤ K.B.c_iii * (∏ j : Fin n, sys.M j) := mul_nonneg K.B.c_iii_pos.le hM_prod_nn
      calc (renFren n K).B.c_iii * (∏ j : Fin n, sys.M j)
          = (K.B.c_iii * (∏ j : Fin n, sys.M j)) * (1 / 2) := by
            change (K.B.c_iii / 2) * (∏ j : Fin n, sys.M j) = _
            ring
        _ ≤ ‖(Catlin.holJacMatrix sys.ψ (Θ z)).det‖ * ‖(Catlin.holJacMatrix Θ z).det‖ :=
            mul_le_mul hψ_e.1 hΘ_lo (by norm_num) (norm_nonneg _)
    · calc ‖(Catlin.holJacMatrix sys.ψ (Θ z)).det‖ * ‖(Catlin.holJacMatrix Θ z).det‖
          ≤ (K.B.C_iii * (∏ j : Fin n, sys.M j)) * 2 :=
            mul_le_mul hψ_e.2 hΘ_hi (norm_nonneg _) (mul_nonneg K.B.C_iii_pos.le hM_prod_nn)
        _ = (2 * K.B.C_iii) * (∏ j : Fin n, sys.M j) := by ring
        _ ≤ (renFren n K).B.C_iii * (∏ j : Fin n, sys.M j) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hM_prod_nn

private theorem renStep6 {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n}
    (hT3 : 3 ≤ T) {R R' η : ℝ} (_hR1 : 1 < R) (hR2 : R ≤ 2) (_hR'1 : 1 ≤ R') (hR'R : R' ≤ R - renCren n T K * η)
    (hw₀_nn : 0 ≤ η) (hη_le : η ≤ renEtaRen n T K)
    {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {Θ ΘInv : Cn n → Cn n}
    (hΘ_hol : IsHolPolyMap Θ) (hΘInv_hol : IsHolPolyMap ΘInv)
    (hΘ_L : Function.LeftInverse ΘInv Θ) (hΘ_R : Function.RightInverse ΘInv Θ)
    (hΘ_ct : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ renCren n T K * η)
    (hΘInv_ct : CTnorm T (closedPolydiscR n 4) (ΘInv - _root_.id) ≤ renCren n T K * η)
    (h_maps : Set.MapsTo Θ (polydiscR n R') (polydiscR n R)) :
    (∀ (k i : Fin n), 1 ≤ k.val → k.val < μ →
      ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R',
        ‖wirt α β ((VField.pullback Θ (sys.L k)).coeff i) z‖ ≤
          (renFren n K).B.C (midxAbs α + midxAbs β)) ∧
    (∀ k : Fin n, 1 ≤ k.val → k.val ≤ p → ∀ z ∈ polydiscR n R',
      (renFren n K).B.c_viii ≤
        (CVField.ddbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
          (CVField.ofHol (VField.pullback Θ (sys.L k)))
          (CVField.ofBar (VField.pullback Θ (sys.L k))) z).re ∧
      (CVField.ddbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
        (CVField.ofHol (VField.pullback Θ (sys.L k)))
        (CVField.ofBar (VField.pullback Θ (sys.L k))) z).re ≤
          (renFren n K).B.C_viii) ∧
    (∀ z ∈ polydiscR n R',
      (renFren n K).B.c_viii ≤
        ‖(leviSubmatrix (fun j => VField.pullback Θ (sys.L j)) p
          (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (sys.hpv.trans sys.hvn)) z).det‖ ∧
      ‖(leviSubmatrix (fun j => VField.pullback Θ (sys.L j)) p
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (sys.hpv.trans sys.hvn)) z).det‖ ≤
        (renFren n K).B.C_viii) := by
  have hcr_nn : 0 ≤ renCren n T K * η :=
    mul_nonneg (zero_le_one.trans (one_le_renCren n T K)) hw₀_nn
  have hCren_eta_one : renCren n T K * η ≤ 1 := by
    have hcr_pos : 0 < renCren n T K := lt_of_lt_of_le zero_lt_one (one_le_renCren n T K)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hη_bd : η ≤ 1 / (2 * ((n : ℝ) + 1) * renCren n T K) :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hmul : renCren n T K * η ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      calc renCren n T K * η
          ≤ renCren n T K * (1 / (2 * ((n : ℝ) + 1) * renCren n T K)) := by gcongr
        _ = 1 / (2 * ((n : ℝ) + 1)) := by field_simp [hcr_pos.ne', hn1_pos.ne']
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hΘ_4_one : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ 1 := hΘ_ct.trans hCren_eta_one
  have hΘInv_4_one : CTnorm T (closedPolydiscR n 4) (ΘInv - _root_.id) ≤ 1 :=
    hΘInv_ct.trans hCren_eta_one
  have hΘ_diff : Differentiable ℂ Θ := hΘ_hol.differentiable
  have hΘInv_diff : Differentiable ℂ ΘInv := hΘInv_hol.differentiable
  have hpb_eq : ∀ (k i : Fin n) (z : Cn n),
      (VField.pullback Θ (sys.L k)).coeff i z =
        ∑ j : Fin n, dz j (fun y => ΘInv y i) (Θ z) * (sys.L k).coeff j (Θ z) := fun k i z =>
    VField.pullback_coeff_of_inv isOpen_univ isOpen_univ
      hΘ_diff.differentiableOn hΘInv_diff.differentiableOn (Set.mapsTo_univ _ _)
      (fun w _ => hΘ_L w) (fun w _ => hΘ_R w) (sys.L k) i (Set.mem_univ z)
  have hΘ_bi_univ : IsBiholomorphOn Θ Set.univ Set.univ :=
    ⟨isOpen_univ, isOpen_univ, hΘ_diff.differentiableOn, Set.mapsTo_univ _ _,
      ΘInv, hΘInv_diff.differentiableOn, Set.mapsTo_univ _ _,
      fun w _ => hΘ_L w, fun z _ => hΘ_R z⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k i hk1 hkμ α β z hz
    let m : ℕ := midxAbs α + midxAbs β
    let G : Cn n → ℂ := fun y =>
      ∑ j : Fin n, dz j (fun u => ΘInv u i) y * (sys.L k).coeff j y
    have hcoeff_fun : (VField.pullback Θ (sys.L k)).coeff i = G ∘ Θ := by
      funext w
      exact hpb_eq k i w
    have hLk_cd : ∀ j : Fin n, ContDiffOn ℝ ∞ ((sys.L k).coeff j) (polydiscR n R) := fun j =>
      (VField.contDiffOn_iff_coeff (sys.L k) (polydiscR n R)).mp
        (sys.smooth_Lk k hk1 hkμ) j
    have hdzΘI_cd : ∀ j : Fin n, ContDiffOn ℝ ∞ (dz j (fun u => ΘInv u i)) Set.univ := fun j =>
      (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp
        hΘInv_diff).differentiableOn.contDiffOn_real isOpen_univ le_rfl).dz isOpen_univ j
    have hG_cd : ContDiffOn ℝ ∞ G (polydiscR n R) :=
      ContDiffOn.sum fun j _ => ((hdzΘI_cd j).mono (Set.subset_univ _)).mul (hLk_cd j)
    have hG_bd : ∀ a b : Fin n → ℕ, midxAbs a + midxAbs b ≤ m →
        ‖wirt a b G (Θ z)‖ ≤ (n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m := by
      intro a b hab
      have hΘzR : Θ z ∈ polydiscR n R := h_maps hz
      have hΘz3 : Θ z ∈ closedPolydiscR n 3 := fun s => (hΘzR s).le.trans (by linarith)
      have hterm_bd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
          ‖wirt a b (fun y => dz j (fun u => ΘInv u i) y * (sys.L k).coeff j y) (Θ z)‖ ≤
            (2 : ℝ) ^ m * renMhol m * renKsum K m := by
        intro j _
        have hm1 : 0 ≤ renMhol m := (by norm_num : (0 : ℝ) ≤ 5).trans (five_le_renMhol m)
        have hm2 : 0 ≤ renKsum K m := (renKsum_pos K m).le
        have hf1_bd : ∀ u v : Fin n → ℕ, midxAbs u + midxAbs v ≤ m →
            ‖wirt u v (dz j (fun y => ΘInv y i)) (Θ z)‖ ≤ renMhol m := by
          intro u v huv
          have hdz_diff : Differentiable ℂ (dz j (fun y => ΘInv y i)) :=
            differentiableOn_univ.mp
              (((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp
                hΘInv_diff).differentiableOn.dz_holomorphic isOpen_univ j)
          by_cases hv : v = 0
          · subst hv
            rw [midxAbs_zero, add_zero] at huv
            have hcdI : ContDiffOn ℝ ∞ (fun y => ΘInv y i) Set.univ :=
              ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiable.comp
                hΘInv_diff).differentiableOn.contDiffOn_real isOpen_univ le_rfl
            rw [wirt_dz_on j u 0 hcdI isOpen_univ (by simp) (Set.mem_univ (Θ z))]
            have hle : midxAbs (u + Pi.single j 1) ≤ m + 1 := by
              rw [midxAbs_add_single_one]
              omega
            exact norm_wirt_hol_cauchy hΘInv_diff hΘInv_4_one hΘz3 i (u + Pi.single j 1) hle
          · rw [ren_wirt_hol_antihol_zero hdz_diff u hv (Θ z), norm_zero]
            exact hm1
        have hf2_bd : ∀ u v : Fin n → ℕ, midxAbs u + midxAbs v ≤ m →
            ‖wirt u v ((sys.L k).coeff j) (Θ z)‖ ≤ renKsum K m := by
          intro u v huv
          exact (sys.cl_vii k j hk1 hkμ u v (Θ z) hΘzR).trans (le_renKsum K huv)
        exact norm_wirt_mul_le (isOpen_polydiscR R)
          ((hdzΘI_cd j).mono (Set.subset_univ _)) (hLk_cd j)
          hm1 hm2 hΘzR hf1_bd hf2_bd hab
      rw [wirt_sum_on a b Finset.univ
        (fun j _ => ((hdzΘI_cd j).mono (Set.subset_univ _)).mul (hLk_cd j))
        (isOpen_polydiscR R) (by simp) hΘzR]
      calc ‖∑ j : Fin n, wirt a b (fun y => dz j (fun u => ΘInv u i) y * (sys.L k).coeff j y) (Θ z)‖
          ≤ ∑ j : Fin n, ‖wirt a b (fun y => dz j (fun u => ΘInv u i) y * (sys.L k).coeff j y) (Θ z)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, (2 : ℝ) ^ m * renMhol m * renKsum K m :=
            Finset.sum_le_sum hterm_bd
        _ = (n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hz3 : z ∈ closedPolydiscR n 3 := fun s => (hz s).le.trans (by linarith)
    have hMK : ∀ (u : Fin n → ℕ) (r : Fin n), 1 ≤ midxAbs u → midxAbs u ≤ m →
        ‖wirt u 0 (fun y => Θ y r) z‖ ≤ renMhol m := fun u r _ hum =>
      norm_wirt_hol_cauchy hΘ_diff hΘ_4_one hz3 r u (hum.trans (Nat.le_succ m))
    have hMf_nn : 0 ≤ (n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m := by
      have hm1 := (by norm_num : (0 : ℝ) ≤ 5).trans (five_le_renMhol m)
      have hm2 := (renKsum_pos K m).le
      positivity
    have hfdb := Catlin.Cited.faaDiBruno_uniform_norm_le (isOpen_polydiscR R') (isOpen_polydiscR R)
      hΘ_diff.differentiableOn h_maps (hG_cd.of_le (by simp))
      (le_rfl : midxAbs α + midxAbs β ≤ m) hz hMf_nn
      (fun a b hab _ => hG_bd a b hab) hMK
    have hmax : max (renMhol m) 1 = renMhol m :=
      max_eq_left ((by norm_num : (1 : ℝ) ≤ 5).trans (five_le_renMhol m))
    rw [hcoeff_fun]
    rw [hmax] at hfdb
    change ‖wirt α β (G ∘ Θ) z‖ ≤ renBoundC n K m
    refine hfdb.trans ?_
    unfold renBoundC
    have h1 : (n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m ≤
        max (renKsum K m + 4 * (n : ℝ) + 4) ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) :=
      le_max_right _ _
    have hmpow : 0 ≤ (renMhol m) ^ m := pow_nonneg ((by norm_num : (0 : ℝ) ≤ 5).trans (five_le_renMhol m)) m
    have hcore : (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
          ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) * (renMhol m) ^ m ≤
        (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
          max (renKsum K m + 4 * (n : ℝ) + 4) ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) *
          (renMhol m) ^ m := by
      gcongr
    linarith [(by positivity : 0 ≤ 4 * (n : ℝ) + 4)]
  · intro k hk1 hkp z hz
    have hbi := (hΘ_bi_univ.restr_source (isOpen_polydiscR R') (Set.subset_univ _)).2.2
    have hr1_c2 : ContDiffAt ℝ 2 (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) (Θ z) :=
      (sys.smooth_r1.cplx.contDiffAt ((isOpen_polydiscR R).mem_nhds (h_maps hz))).of_le (by simp)
    have hpb_dd := CVField.pullback_ddbar hbi
      (CVField.ofHol (sys.L k)) (CVField.ofBar (sys.L k)) hz hr1_c2
    rw [CVField.pullback_ofHol, CVField.pullback_ofBar] at hpb_dd
    change (renFren n K).B.c_viii ≤
        (CVField.ddbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩) ∘ Θ)
          (CVField.ofHol (VField.pullback Θ (sys.L k)))
          (CVField.ofBar (VField.pullback Θ (sys.L k))) z).re ∧
      (CVField.ddbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩) ∘ Θ)
        (CVField.ofHol (VField.pullback Θ (sys.L k)))
        (CVField.ofBar (VField.pullback Θ (sys.L k))) z).re ≤
          (renFren n K).B.C_viii
    rw [hpb_dd]
    have hlevi := sys.cl_viii_levi k hk1 hkp (Θ z) (h_maps hz)
    change K.B.c_viii / 2 ≤ _ ∧ _ ≤ 2 * K.B.C_viii
    refine ⟨?_, ?_⟩
    · linarith [K.B.c_viii_pos, hlevi.1]
    · linarith [K.B.C_viii_pos, hlevi.2]
  · intro z hz
    have hp_lt_n : p < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self p) (sys.hpv.trans sys.hvn)
    let A : Matrix (Fin p) (Fin p) ℂ :=
      leviSubmatrix (fun j => VField.pullback Θ (sys.L j)) p hp_lt_n z
    let B : Matrix (Fin p) (Fin p) ℂ := leviSubmatrix sys.L p hp_lt_n (Θ z)
    have hΘzR : Θ z ∈ polydiscR n R := h_maps hz
    have hΘz4 : Θ z ∈ closedPolydiscR n 4 := fun s => (hΘzR s).le.trans (by linarith)
    have hdzΘI_diff : ∀ (l j : Fin n),
        ‖dz j (fun y => ΘInv y l) (Θ z) - (if l = j then 1 else 0)‖ ≤ renCren n T K * η := by
      intro l j
      have hsub_diff : Differentiable ℂ (ΘInv - (_root_.id : Cn n → Cn n)) :=
        hΘInv_diff.sub differentiable_id
      have hsub := norm_wirt_le_CTnorm (T := T) (isCompact_closedPolydiscR 4) hsub_diff (i := l)
        (ν := Pi.single j 1) (by rw [midxAbs_single_one]; omega) hΘz4
      have hw_cd : ContDiffOn ℝ ∞ (fun y : Cn n => (ΘInv - (_root_.id : Cn n → Cn n)) y l) Set.univ :=
        ((EuclideanSpace.proj l : Cn n →L[ℂ] ℂ).differentiable.comp
          hsub_diff).differentiableOn.contDiffOn_real isOpen_univ le_rfl
      have hdw : dz j (fun y => (ΘInv - (_root_.id : Cn n → Cn n)) y l) (Θ z) =
          wirt (Pi.single j 1) 0 (fun y => (ΘInv - (_root_.id : Cn n → Cn n)) y l) (Θ z) := by
        simpa using dz_wirt_on j 0 0 hw_cd isOpen_univ (by simp) (Set.mem_univ (Θ z))
      rw [← ren_dz_sub_coord hΘInv_diff j l (Θ z)]
      change ‖dz j (fun y => (ΘInv - (_root_.id : Cn n → Cn n)) y l) (Θ z)‖ ≤ renCren n T K * η
      rw [hdw]
      exact hsub.trans hΘInv_ct
    have hB_entry : ∀ r c : Fin p, ‖B r c‖ ≤ K.B.C 0 := fun r c => by
      have hr1 : 1 ≤ r.val + 1 := by omega
      have hrμ : r.val + 1 < μ := by
        have := r.isLt
        have := sys.hpv
        omega
      simpa [B, midxAbs] using sys.cl_vii ⟨r.val + 1, by omega⟩ ⟨c.val + 1, by omega⟩
        hr1 hrμ 0 0 (Θ z) hΘzR
    have hAB_diff : ∀ r c : Fin p,
        ‖A r c - B r c‖ ≤ (n : ℝ) * K.B.C 0 * (renCren n T K * η) := by
      intro r c
      let r' : Fin n := ⟨r.val + 1, by omega⟩
      let c' : Fin n := ⟨c.val + 1, by omega⟩
      have hr1 : 1 ≤ r'.val := by dsimp [r']; omega
      have hrμ : r'.val < μ := by dsimp [r']; have := r.isLt; have := sys.hpv; omega
      have hA_eq : A r c = ∑ j : Fin n, dz j (fun y => ΘInv y c') (Θ z) * (sys.L r').coeff j (Θ z) :=
        hpb_eq r' c' z
      have hB_eq : B r c = ∑ j : Fin n, (if c' = j then (1 : ℂ) else 0) * (sys.L r').coeff j (Θ z) := by
        simp [B, r', c', Finset.sum_ite_eq Finset.univ c']
      rw [hA_eq, hB_eq, ← Finset.sum_sub_distrib]
      have hterm : ∀ j : Fin n,
          ‖dz j (fun y => ΘInv y c') (Θ z) * (sys.L r').coeff j (Θ z) -
              (if c' = j then (1 : ℂ) else 0) * (sys.L r').coeff j (Θ z)‖ ≤
            K.B.C 0 * (renCren n T K * η) := fun j => by
        have hf : dz j (fun y => ΘInv y c') (Θ z) * (sys.L r').coeff j (Θ z) -
              (if c' = j then (1 : ℂ) else 0) * (sys.L r').coeff j (Θ z) =
            (dz j (fun y => ΘInv y c') (Θ z) - (if c' = j then (1 : ℂ) else 0)) *
              (sys.L r').coeff j (Θ z) := by ring
        rw [hf, norm_mul]
        have hL_bd : ‖(sys.L r').coeff j (Θ z)‖ ≤ K.B.C 0 := by
          simpa [midxAbs] using sys.cl_vii r' j hr1 hrμ 0 0 (Θ z) hΘzR
        calc ‖dz j (fun y => ΘInv y c') (Θ z) - (if c' = j then 1 else 0)‖ * ‖(sys.L r').coeff j (Θ z)‖
            ≤ (renCren n T K * η) * K.B.C 0 :=
              mul_le_mul (hdzΘI_diff c' j) hL_bd (norm_nonneg _) hcr_nn
          _ = K.B.C 0 * (renCren n T K * η) := mul_comm _ _
      calc ‖∑ j : Fin n, (dz j (fun y => ΘInv y c') (Θ z) * (sys.L r').coeff j (Θ z) -
              (if c' = j then 1 else 0) * (sys.L r').coeff j (Θ z))‖
          ≤ ∑ j : Fin n, ‖dz j (fun y => ΘInv y c') (Θ z) * (sys.L r').coeff j (Θ z) -
              (if c' = j then 1 else 0) * (sys.L r').coeff j (Θ z)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, K.B.C 0 * (renCren n T K * η) := Finset.sum_le_sum fun j _ => hterm j
        _ = (n : ℝ) * K.B.C 0 * (renCren n T K * η) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hη_det : renDetSlope n T K * η ≤ min 1 (K.B.c_viii / 2) := by
      have hdet_pos := renDetSlope_pos n T K
      have hbd : η ≤ min 1 (K.B.c_viii / 2) / renDetSlope n T K :=
        hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
      calc renDetSlope n T K * η
          ≤ renDetSlope n T K * (min 1 (K.B.c_viii / 2) / renDetSlope n T K) := by gcongr
        _ = min 1 (K.B.c_viii / 2) := by field_simp [hdet_pos.ne']
    have hAB_le_one : (n : ℝ) * K.B.C 0 * (renCren n T K * η) ≤ 1 := by
      have hc0 := (K.B.C_pos 0).le
      have hcr_pos := (zero_le_one.trans (one_le_renCren n T K))
      have hslope : (n : ℝ) * K.B.C 0 * renCren n T K ≤ renDetSlope n T K := by
        unfold renDetSlope
        have hfac_nn : 0 ≤ (n.factorial : ℝ) * ((n : ℝ) + 1) ^ 2 * (K.B.C 0 + 1) ^ n * K.B.C 0 := by
          positivity
        have hn1 : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
        nlinarith [mul_nonneg hcr_pos hc0]
      have h1 : (n : ℝ) * K.B.C 0 * (renCren n T K * η) ≤ renDetSlope n T K * η := by
        calc (n : ℝ) * K.B.C 0 * (renCren n T K * η)
            = ((n : ℝ) * K.B.C 0 * renCren n T K) * η := by ring
          _ ≤ renDetSlope n T K * η := mul_le_mul_of_nonneg_right hslope hw₀_nn
      exact h1.trans (hη_det.trans (min_le_left _ _))
    have hA_entry : ∀ r c : Fin p, ‖A r c‖ ≤ K.B.C 0 + 1 := fun r c => by
      have htri := norm_add_le (A r c - B r c) (B r c)
      rw [sub_add_cancel] at htri
      linarith [hAB_diff r c, hB_entry r c]
    have hB_entry' : ∀ r c : Fin p, ‖B r c‖ ≤ K.B.C 0 + 1 := fun r c =>
      (hB_entry r c).trans (by linarith)
    have hdet_diff : ‖A.det - B.det‖ ≤ K.B.c_viii / 2 := by
      rw [Matrix.det_apply', Matrix.det_apply', ← Finset.sum_sub_distrib]
      have hperm : ∀ σ : Equiv.Perm (Fin p),
          ‖Equiv.Perm.sign σ • ∏ k : Fin p, A (σ k) k -
              Equiv.Perm.sign σ • ∏ k : Fin p, B (σ k) k‖ ≤
            (p : ℝ) * (K.B.C 0 + 1) ^ p * ((n : ℝ) * K.B.C 0 * (renCren n T K * η)) := by
        intro σ
        rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
        have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        have hpr := ren_norm_finset_prod_sub_le Finset.univ (fun k => A (σ k) k) (fun k => B (σ k) k)
          (by linarith [K.B.C_pos 0] : (1 : ℝ) ≤ K.B.C 0 + 1)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (K.B.C_pos 0).le) hcr_nn)
          (fun k _ => hA_entry (σ k) k) (fun k _ => hB_entry' (σ k) k)
          (fun k _ => hAB_diff (σ k) k)
        simpa [Finset.card_fin] using hpr
      have hsum := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun σ _ => hperm σ)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hsum
      have hp_fac : (p.factorial : ℝ) ≤ (n.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le hp_lt_n.le
      have hp_le : (p : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (hp_lt_n.le.trans (Nat.le_succ n))
      have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hpow_le : (K.B.C 0 + 1) ^ p ≤ (K.B.C 0 + 1) ^ n :=
        pow_le_pow_right₀ (by linarith [K.B.C_pos 0]) hp_lt_n.le
      have hdet_bnd : (p.factorial : ℝ) * ((p : ℝ) * (K.B.C 0 + 1) ^ p *
            ((n : ℝ) * K.B.C 0 * (renCren n T K * η))) ≤ renDetSlope n T K * η := by
        have hc0 := (K.B.C_pos 0).le
        have hstep1 : (p : ℝ) * (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
          have : (p : ℝ) * (n : ℝ) ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) :=
            mul_le_mul hp_le hn_le (Nat.cast_nonneg n) (by positivity)
          linarith [sq ((n : ℝ) + 1)]
        have hmain : (p.factorial : ℝ) * (p : ℝ) * (K.B.C 0 + 1) ^ p * (n : ℝ) * K.B.C 0 ≤
            (n.factorial : ℝ) * ((n : ℝ) + 1) ^ 2 * (K.B.C 0 + 1) ^ n * K.B.C 0 := by
          have h1 : (p.factorial : ℝ) * ((p : ℝ) * (n : ℝ)) * (K.B.C 0 + 1) ^ p * K.B.C 0 ≤
              (n.factorial : ℝ) * (((n : ℝ) + 1) ^ 2) * (K.B.C 0 + 1) ^ n * K.B.C 0 := by
            gcongr
          linarith
        have hslope2 : ((n.factorial : ℝ) * ((n : ℝ) + 1) ^ 2 * (K.B.C 0 + 1) ^ n * K.B.C 0) *
            renCren n T K ≤ renDetSlope n T K := by
          unfold renDetSlope
          have hcr1 := zero_le_one.trans (one_le_renCren n T K)
          have : 0 ≤ (((n : ℝ) + 1) * K.B.C 0 + 1) * renCren n T K := by positivity
          linarith
        calc (p.factorial : ℝ) * ((p : ℝ) * (K.B.C 0 + 1) ^ p *
                ((n : ℝ) * K.B.C 0 * (renCren n T K * η)))
            = ((p.factorial : ℝ) * (p : ℝ) * (K.B.C 0 + 1) ^ p * (n : ℝ) * K.B.C 0) *
                (renCren n T K * η) := by ring
          _ ≤ ((n.factorial : ℝ) * ((n : ℝ) + 1) ^ 2 * (K.B.C 0 + 1) ^ n * K.B.C 0) *
                (renCren n T K * η) := mul_le_mul_of_nonneg_right hmain hcr_nn
          _ = (((n.factorial : ℝ) * ((n : ℝ) + 1) ^ 2 * (K.B.C 0 + 1) ^ n * K.B.C 0) *
                renCren n T K) * η := by ring
          _ ≤ renDetSlope n T K * η := mul_le_mul_of_nonneg_right hslope2 hw₀_nn
      simp only [Units.smul_def, zsmul_eq_mul] at hsum
      exact hsum.trans (hdet_bnd.trans (hη_det.trans (min_le_right _ _)))
    have hB_det := sys.cl_viii_det (Θ z) hΘzR
    have htri1 : ‖B.det‖ ≤ ‖A.det‖ + ‖A.det - B.det‖ := by
      have := norm_add_le A.det (B.det - A.det)
      rw [add_sub_cancel, norm_sub_rev] at this
      exact this
    have htri2 : ‖A.det‖ ≤ ‖B.det‖ + ‖A.det - B.det‖ := by
      have := norm_add_le B.det (A.det - B.det)
      rw [add_sub_cancel] at this
      exact this
    change K.B.c_viii / 2 ≤ ‖A.det‖ ∧ ‖A.det‖ ≤ 2 * K.B.C_viii
    refine ⟨by linarith [hB_det.1], ?_⟩
    have hc8_le : K.B.c_viii / 2 ≤ K.B.C_viii := by
      linarith [K.B.c_viii_le_one, K.B.one_le_C_viii]
    linarith [hB_det.2]

private theorem renStep7 {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n}
    {R R' η : ℝ} (hR1 : 1 < R) {w₀ : Cn n} (hw₀_sup : supNorm w₀ ≤ η)
    (hη_le : η ≤ renEtaRen n T K)
    (hw₀_one : w₀ ∈ closedPolydiscR n 1) (hw₀_poly : w₀ ∈ polydiscR n R)
    {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {Θ ΘInv : Cn n → Cn n}
    (hΘ_hol : IsHolPolyMap Θ) (hΘInv_hol : IsHolPolyMap ΘInv)
    (hΘ_L : Function.LeftInverse ΘInv Θ) (hΘ_R : Function.RightInverse ΘInv Θ)
    (hΘ_zero : Θ 0 = w₀)
    (h_maps_closed : Set.MapsTo Θ (closedPolydiscR n R') (closedPolydiscR n R)) :
    Set.MapsTo (sys.ψ ∘ Θ) (closedPolydiscR n R') S_pt.U₀ ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      (renFren n K).c_piv ≤
        ‖(VField.pullback Θ (sys.L k)).apply (cplx (sys.rSys k ∘ Θ)) 0‖) := by
  refine ⟨fun z hz => sys.mapsTo_closed (h_maps_closed hz), fun k hkp hkμ => ?_⟩
  have hΘ_diff : Differentiable ℂ Θ := hΘ_hol.differentiable
  have hΘInv_diff : Differentiable ℂ ΘInv := hΘInv_hol.differentiable
  have hΘ_bi_univ : IsBiholomorphOn Θ Set.univ Set.univ :=
    ⟨isOpen_univ, isOpen_univ, hΘ_diff.differentiableOn, Set.mapsTo_univ _ _,
      ΘInv, hΘInv_diff.differentiableOn, Set.mapsTo_univ _ _,
      fun w _ => hΘ_L w, fun z _ => hΘ_R z⟩
  have hrk_cd : ContDiffOn ℝ ∞ (cplx (sys.rSys k)) (polydiscR n R) :=
    (sys.smooth_rk k hkp hkμ).cplx
  have hrk_at : DifferentiableAt ℝ (cplx (sys.rSys k)) (Θ 0) := by
    rw [hΘ_zero]
    exact (hrk_cd.contDiffAt ((isOpen_polydiscR R).mem_nhds hw₀_poly)).differentiableAt (by simp)
  have hpb := VField.pullback_apply hΘ_bi_univ (sys.L k) (Set.mem_univ 0) hrk_at
  change (VField.pullback Θ (sys.L k)).apply (cplx (sys.rSys k) ∘ Θ) 0 =
    (sys.L k).apply (cplx (sys.rSys k)) (Θ 0) at hpb
  change (renFren n K).c_piv ≤ ‖(VField.pullback Θ (sys.L k)).apply (cplx (sys.rSys k) ∘ Θ) 0‖
  rw [hpb, hΘ_zero]
  let g : Cn n → ℂ := (sys.L k).apply (cplx (sys.rSys k))
  have hk1 : 1 ≤ k.val := Nat.le_trans (Nat.le_add_left 1 p) hkp
  have hLk_cd : ∀ j : Fin n, ContDiffOn ℝ ∞ ((sys.L k).coeff j) (polydiscR n R) := fun j =>
    (VField.contDiffOn_iff_coeff (sys.L k) (polydiscR n R)).mp (sys.smooth_Lk k hk1 hkμ) j
  have hg_cd : ContDiffOn ℝ ∞ g (polydiscR n R) := by
    have heq : g = fun w => ∑ j : Fin n, (sys.L k).coeff j w * dz j (cplx (sys.rSys k)) w :=
      funext fun w => rfl
    rw [heq]
    exact ContDiffOn.sum fun j _ => (hLk_cd j).mul (hrk_cd.dz (isOpen_polydiscR R) j)
  have hsub1 : closedPolydiscR n 1 ⊆ polydiscR n R :=
    fun z hz => closedPolydiscR_subset_polydiscR_of_lt hR1 hz
  let M_piv : ℝ := (n : ℝ) * 2 * renKsum K 1 * (renKsum K 2 + 2)
  have hM_piv_nn : 0 ≤ M_piv := by
    have hk1_nn := (renKsum_pos K 1).le
    have hk2_nn := (renKsum_pos K 2).le
    positivity
  have hderiv_bd : ∀ i : Fin n, ∀ z ∈ closedPolydiscR n 1,
      ‖dz i g z‖ ≤ M_piv ∧ ‖dzbar i g z‖ ≤ M_piv := by
    intro i z hz
    have hzR : z ∈ polydiscR n R := hsub1 hz
    have hterm_wirt : ∀ a b : Fin n → ℕ, midxAbs a + midxAbs b ≤ 1 →
        ∀ j ∈ (Finset.univ : Finset (Fin n)),
          ‖wirt a b (fun w => (sys.L k).coeff j w * dz j (cplx (sys.rSys k)) w) z‖ ≤
            (2 : ℝ) ^ 1 * renKsum K 1 * (renKsum K 2 + 2) := by
      intro a b hab j _
      have hm1 : 0 ≤ renKsum K 1 := (renKsum_pos K 1).le
      have hm2 : 0 ≤ renKsum K 2 + 2 := by linarith [(renKsum_pos K 2).le]
      have hf1 : ∀ u v : Fin n → ℕ, midxAbs u + midxAbs v ≤ 1 →
          ‖wirt u v ((sys.L k).coeff j) z‖ ≤ renKsum K 1 := fun u v huv =>
        (sys.cl_vii k j hk1 hkμ u v z hzR).trans (le_renKsum K huv)
      have hf2 : ∀ u v : Fin n → ℕ, midxAbs u + midxAbs v ≤ 1 →
          ‖wirt u v (dz j (cplx (sys.rSys k))) z‖ ≤ renKsum K 2 + 2 := by
        intro u v huv
        let lin : Cn n → ℂ := fun w => if j = k then 1 else 0
        have hev_rk : cplx (sys.rSys k) =ᶠ[nhds z]
            (fun w => 2 * ((w k).re : ℂ)) + cplx (sys.Rk k) := by
          filter_upwards [(isOpen_polydiscR R).mem_nhds hzR] with w hw
          change ((sys.rSys k w : ℝ) : ℂ) = 2 * ((w k).re : ℂ) + (sys.Rk k w : ℂ)
          rw [sys.cl_vi_eq k hkp hkμ w hw]
          push_cast; rfl
        have hev_dz : dz j (cplx (sys.rSys k)) =ᶠ[nhds z]
            lin + dz j (cplx (sys.Rk k)) := by
          filter_upwards [(isOpen_polydiscR R).mem_nhds hzR] with w hw
          have hev_w : cplx (sys.rSys k) =ᶠ[nhds w]
              (fun y => 2 * ((y k).re : ℂ)) + cplx (sys.Rk k) := by
            filter_upwards [(isOpen_polydiscR R).mem_nhds hw] with y hy
            change ((sys.rSys k y : ℝ) : ℂ) = 2 * ((y k).re : ℂ) + (sys.Rk k y : ℂ)
            rw [sys.cl_vi_eq k hkp hkμ y hy]
            push_cast; rfl
          have h1cd : ContDiffOn ℝ ∞ (fun y : Cn n => 2 * ((y k).re : ℂ)) Set.univ := by
            have heq : (fun y : Cn n => 2 * ((y k).re : ℂ)) =
                (fun y => y k) + (fun y => conj (y k)) := funext fun y => by
              apply Complex.ext <;> (simp [Complex.ofReal_re, Complex.ofReal_im]; try ring)
            rw [heq]
            exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
              (Complex.conjCLE.contDiff.comp
                ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
          have h2cd : ContDiffOn ℝ ∞ (cplx (sys.Rk k)) (polydiscR n R) :=
            (sys.cl_vi_smooth k hkp hkμ).cplx
          have hsum_dz : dz j ((fun y : Cn n => 2 * ((y k).re : ℂ)) + cplx (sys.Rk k)) w =
              dz j (fun y : Cn n => 2 * ((y k).re : ℂ)) w + dz j (cplx (sys.Rk k)) w := by
            have h1 : dz j (fun y : Cn n => 2 * ((y k).re : ℂ)) w =
                wirt (Pi.single j 1) 0 (fun y : Cn n => 2 * ((y k).re : ℂ)) w := by
              simpa using dz_wirt_on j 0 0 (h1cd.mono (Set.subset_univ _)) (isOpen_polydiscR R) (by simp) hw
            have h2 : dz j (cplx (sys.Rk k)) w = wirt (Pi.single j 1) 0 (cplx (sys.Rk k)) w := by
              simpa using dz_wirt_on j 0 0 h2cd (isOpen_polydiscR R) (by simp) hw
            have hs : dz j ((fun y : Cn n => 2 * ((y k).re : ℂ)) + cplx (sys.Rk k)) w =
                wirt (Pi.single j 1) 0 ((fun y : Cn n => 2 * ((y k).re : ℂ)) + cplx (sys.Rk k)) w := by
              have hcd_sum : ContDiffOn ℝ ∞ ((fun y : Cn n => 2 * ((y k).re : ℂ)) + cplx (sys.Rk k))
                  (polydiscR n R) :=
                (h1cd.mono (Set.subset_univ _)).add h2cd
              simpa using dz_wirt_on j 0 0 hcd_sum (isOpen_polydiscR R) (by simp) hw
            rw [hs, wirt_add_on (Pi.single j 1) 0 (h1cd.mono (Set.subset_univ _)) h2cd
              (isOpen_polydiscR R) (by simp) hw, ← h1, ← h2]
          have h1val : dz j (fun y : Cn n => 2 * ((y k).re : ℂ)) w = lin w := by
            have heq1 : (fun y : Cn n => 2 * ((y k).re : ℂ)) = (fun y => y k) + (fun y => conj (y k)) :=
              funext fun y => by apply Complex.ext <;> (simp [Complex.ofReal_re, Complex.ofReal_im]; try ring)
            have hca : ContDiffOn ℝ ∞ (fun y : Cn n => y k) Set.univ :=
              ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.contDiffOn
            have hcb : ContDiffOn ℝ ∞ (fun y : Cn n => conj (y k)) Set.univ :=
              (Complex.conjCLE.contDiff.comp
                ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff).contDiffOn
            have hcab : ContDiffOn ℝ ∞ ((fun y : Cn n => y k) + (fun y : Cn n => conj (y k))) Set.univ :=
              hca.add hcb
            have h1 : dz j ((fun y : Cn n => y k) + (fun y : Cn n => conj (y k))) w =
                wirt (Pi.single j 1) 0 ((fun y : Cn n => y k) + (fun y : Cn n => conj (y k))) w := by
              simpa using dz_wirt_on j 0 0 hcab isOpen_univ (by simp) (Set.mem_univ w)
            rw [heq1, h1, wirt_add_on (Pi.single j 1) 0 hca hcb isOpen_univ (by simp) (Set.mem_univ w),
              wirt_coord_eq, wirt_conj_coord_eq]
            have hne : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := fun h => by
              have := congrFun h j; simp at this
            have hsingle : (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 ↔ j = k := by
              constructor
              · intro h; by_contra hjk; have := congrFun h j; simp [hjk] at this
              · rintro rfl; rfl
            simp [lin, hne, hsingle]
          rw [dz_congr_of_eventuallyEq hev_w j, hsum_dz, h1val]
          rfl
        have hlin_cd : ContDiffOn ℝ ∞ lin (polydiscR n R) := contDiffOn_const
        have hRk_cd : ContDiffOn ℝ ∞ (dz j (cplx (sys.Rk k))) (polydiscR n R) :=
          (sys.cl_vi_smooth k hkp hkμ).cplx.dz (isOpen_polydiscR R) j
        rw [wirt_congr_of_eventuallyEq u v hev_dz,
          wirt_add_on u v hlin_cd hRk_cd (isOpen_polydiscR R) (by simp) hzR]
        have hlin_bd : ‖wirt u v lin z‖ ≤ 2 := by
          by_cases h0 : midxAbs u + midxAbs v = 0
          · have hu0 : u = 0 := midxAbs_eq_zero_iff (by omega)
            have hv0 : v = 0 := midxAbs_eq_zero_iff (by omega)
            subst hu0 hv0
            simp only [wirt_zero, lin]
            split_ifs <;> norm_num
          · rw [wirt_const_of_pos _ (by omega : 1 ≤ midxAbs u + midxAbs v) z, norm_zero]
            norm_num
        have hRk_bd : ‖wirt u v (dz j (cplx (sys.Rk k))) z‖ ≤ renKsum K 2 := by
          rw [wirt_dz_on j u v (sys.cl_vi_smooth k hkp hkμ).cplx (isOpen_polydiscR R) (by simp) hzR]
          have hord : midxAbs (u + Pi.single j 1) + midxAbs v ≤ 2 := by
            rw [midxAbs_add_single_one]; omega
          exact (sys.cl_vi_c k hkp hkμ (u + Pi.single j 1) v z hzR).trans (le_renKsum K hord)
        have htri := norm_add_le (wirt u v lin z) (wirt u v (dz j (cplx (sys.Rk k))) z)
        linarith
      exact norm_wirt_mul_le (isOpen_polydiscR R) (hLk_cd j) (hrk_cd.dz (isOpen_polydiscR R) j)
        hm1 hm2 hzR hf1 hf2 hab
    have hg_sum : g = fun w => ∑ j : Fin n, (sys.L k).coeff j w * dz j (cplx (sys.rSys k)) w := rfl
    have hdz_bd : ‖dz i g z‖ ≤ M_piv := by
      have h1 : dz i g z = wirt (Pi.single i 1) 0 g z := by
        simpa using dz_wirt_on i 0 0 hg_cd (isOpen_polydiscR R) (by simp) hzR
      rw [h1, hg_sum, wirt_sum_on (Pi.single i 1) 0 Finset.univ
        (fun j _ => (hLk_cd j).mul (hrk_cd.dz (isOpen_polydiscR R) j)) (isOpen_polydiscR R) (by simp) hzR]
      calc ‖∑ j : Fin n, wirt (Pi.single i 1) 0 (fun w => (sys.L k).coeff j w * dz j (cplx (sys.rSys k)) w) z‖
          ≤ ∑ j : Fin n, ‖wirt (Pi.single i 1) 0 (fun w => (sys.L k).coeff j w * dz j (cplx (sys.rSys k)) w) z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, (2 : ℝ) ^ 1 * renKsum K 1 * (renKsum K 2 + 2) :=
            Finset.sum_le_sum (hterm_wirt (Pi.single i 1) 0 (by rw [midxAbs_single_one, midxAbs_zero]))
        _ = M_piv := by simp [M_piv]; ring
    have hdzbar_bd : ‖dzbar i g z‖ ≤ M_piv := by
      have h1 : dzbar i g z = wirt 0 (Pi.single i 1) g z := by
        simpa using dzbar_wirt_on i 0 0 hg_cd (isOpen_polydiscR R) (by simp) hzR
      rw [h1, hg_sum, wirt_sum_on 0 (Pi.single i 1) Finset.univ
        (fun j _ => (hLk_cd j).mul (hrk_cd.dz (isOpen_polydiscR R) j)) (isOpen_polydiscR R) (by simp) hzR]
      calc ‖∑ j : Fin n, wirt 0 (Pi.single i 1) (fun w => (sys.L k).coeff j w * dz j (cplx (sys.rSys k)) w) z‖
          ≤ ∑ j : Fin n, ‖wirt 0 (Pi.single i 1) (fun w => (sys.L k).coeff j w * dz j (cplx (sys.rSys k)) w) z‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, (2 : ℝ) ^ 1 * renKsum K 1 * (renKsum K 2 + 2) :=
            Finset.sum_le_sum (hterm_wirt 0 (Pi.single i 1) (by rw [midxAbs_zero, midxAbs_single_one]))
        _ = M_piv := by simp [M_piv]; ring
    exact ⟨hdz_bd, hdzbar_bd⟩
  have hmv := norm_sub_zero_of_wirt_le_on_closedPolydisc (isOpen_polydiscR R) hsub1 hg_cd hM_piv_nn
    (fun i z hz => (hderiv_bd i z hz).1) (fun i z hz => (hderiv_bd i z hz).2) hw₀_one
  have hpiv_slope : 2 * (n : ℝ) * M_piv ≤ renPivSlope n K := by
    unfold renPivSlope M_piv
    linarith
  have hdiff_piv : ‖g w₀ - g 0‖ ≤ K.c_piv / 2 := by
    have hps_pos := lt_of_lt_of_le zero_lt_one (one_le_renPivSlope n K)
    have hη_piv : η ≤ K.c_piv / (2 * renPivSlope n K) :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))))
    calc ‖g w₀ - g 0‖ ≤ 2 * (n : ℝ) * M_piv * supNorm w₀ := hmv
      _ ≤ renPivSlope n K * η :=
          mul_le_mul hpiv_slope hw₀_sup (Catlin.Cited.cnSupNorm_nonneg w₀) hps_pos.le
      _ ≤ renPivSlope n K * (K.c_piv / (2 * renPivSlope n K)) := by gcongr
      _ = K.c_piv / 2 := by field_simp [hps_pos.ne']
  have hp0 := sys.pivots_ge k hkp hkμ
  have htri : ‖g 0‖ ≤ ‖g w₀‖ + ‖g w₀ - g 0‖ := by
    have := norm_add_le (g w₀) (g 0 - g w₀)
    rw [add_sub_cancel, norm_sub_rev] at this
    exact this
  change K.c_piv / 2 ≤ ‖g w₀‖
  linarith

private theorem renQfn_contDiff {n p : ℕ} (hn : 0 < n) :
    ContDiff ℝ ∞ (fun w : Cn n =>
      2 * ((w ⟨0, hn⟩).re : ℂ) +
        ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) := by
  have heq1 : (fun w : Cn n => 2 * ((w ⟨0, hn⟩).re : ℂ)) =
      (fun w => w ⟨0, hn⟩) + (fun w => conj (w ⟨0, hn⟩)) := funext fun w => by
    apply Complex.ext <;> (simp [Complex.ofReal_re, Complex.ofReal_im]; try ring)
  have h1 : ContDiff ℝ ∞ (fun w : Cn n => 2 * ((w ⟨0, hn⟩).re : ℂ)) := by
    rw [heq1]
    exact ((EuclideanSpace.proj ⟨0, hn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
      (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj ⟨0, hn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  have h2 : ContDiff ℝ ∞ (fun w : Cn n =>
      ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) := by
    refine ContDiff.sum fun k _ => ?_
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · have heq : (fun w : Cn n => if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) =
          (fun w : Cn n => w k) * (fun w : Cn n => conj (w k)) := funext fun w => by
        simp only [hk]
        have h := Complex.mul_conj (w k)
        rw [Complex.normSq_eq_norm_sq] at h
        simpa using h.symm
      rw [heq]
      exact ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.mul
        (Complex.conjCLE.contDiff.comp
          ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
    · have heq : (fun w : Cn n => if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) =
          fun _ => 0 := funext fun w => by simp [hk]
      rw [heq]; exact contDiff_const
  exact h1.add h2

private theorem renQfn_real_contDiff {n p : ℕ} (hn : 0 < n) :
    ContDiff ℝ ∞ (fun w : Cn n =>
      2 * (w ⟨0, hn⟩).re +
        ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) := by
  have h1 : ContDiff ℝ ∞ (fun w : Cn n => 2 * (w ⟨0, hn⟩).re) :=
    contDiff_const.mul (Complex.reCLM.contDiff.comp
      ((EuclideanSpace.proj ⟨0, hn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  have h2 : ContDiff ℝ ∞ (fun w : Cn n =>
      ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) := by
    refine ContDiff.sum fun k _ => ?_
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · have heq : (fun w : Cn n => if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) =
          fun w => ‖w k‖ ^ 2 := funext fun w => by simp [hk]
      rw [heq]
      have hsq : (fun w : Cn n => ‖w k‖ ^ 2) = fun w => ((w k).re) ^ 2 + ((w k).im) ^ 2 :=
        funext fun w => by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
      rw [hsq]
      exact ((Complex.reCLM.contDiff.comp
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff).pow 2).add
        ((Complex.imCLM.contDiff.comp
          ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff).pow 2)
    · have heq : (fun w : Cn n => if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0) =
          fun _ => 0 := funext fun w => by simp [hk]
      rw [heq]; exact contDiff_const
  exact h1.add h2

private theorem renQfn_wirt_at_zero {n p : ℕ} (hn : 0 < n) (α β : Fin n → ℕ) :
    wirt α β (fun w : Cn n =>
      2 * ((w ⟨0, hn⟩).re : ℂ) +
        ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) 0 =
      wirt α β (fun w : Cn n => 2 * ((w ⟨0, hn⟩).re : ℂ)) 0 +
        ∑ k : Fin n,
          (if 1 ≤ k.val ∧ k.val ≤ p then
            (if α = Pi.single k 1 then (1 : ℂ) else 0) * (if β = Pi.single k 1 then 1 else 0)
          else 0) := by
  let q1 : Cn n → ℂ := fun w => 2 * ((w ⟨0, hn⟩).re : ℂ)
  let qterm : Fin n → Cn n → ℂ := fun k w =>
    if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0
  have h1cd : ContDiffOn ℝ ∞ q1 Set.univ := by
    have heq : q1 = (fun w : Cn n => w ⟨0, hn⟩) + (fun w : Cn n => conj (w ⟨0, hn⟩)) := funext fun w => by
      apply Complex.ext <;> (simp [q1, Complex.ofReal_re, Complex.ofReal_im]; try ring)
    rw [heq]
    exact (((EuclideanSpace.proj ⟨0, hn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
      (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj ⟨0, hn⟩ : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
  have hqt : ∀ k : Fin n, ContDiffOn ℝ ∞ (qterm k) Set.univ := fun k => by
    by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
    · have heq : qterm k = (fun w : Cn n => w k) * (fun w : Cn n => conj (w k)) := funext fun w => by
        simp only [qterm, hk]
        have h := Complex.mul_conj (w k)
        rw [Complex.normSq_eq_norm_sq] at h
        simpa using h.symm
      rw [heq]
      exact (((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.mul
        (Complex.conjCLE.contDiff.comp
          ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)).contDiffOn
    · have heq : qterm k = fun _ => 0 := funext fun w => by simp [qterm, hk]
      rw [heq]; exact contDiffOn_const
  have h2cd : ContDiffOn ℝ ∞ (fun w => ∑ k : Fin n, qterm k w) Set.univ :=
    ContDiffOn.sum fun k _ => hqt k
  change wirt α β (q1 + fun w => ∑ k : Fin n, qterm k w) 0 = _
  rw [wirt_add_on α β h1cd h2cd isOpen_univ (by simp) (Set.mem_univ 0),
    wirt_sum_on α β Finset.univ (fun k _ => hqt k) isOpen_univ (by simp) (Set.mem_univ 0)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
  · have heq : qterm k = fun w => (‖w k‖ : ℂ) ^ 2 := funext fun w => by simp [qterm, hk]
    rw [heq, wirt_normSq_at_zero]
    simp only [hk.1, hk.2, and_self, ↓reduceIte]
  · have heq : qterm k = fun _ => 0 := funext fun w => by simp [qterm, hk]
    simp only [hk, ↓reduceIte]
    rw [heq, wirt_zero_fn_all]

private theorem ren_fderiv_real_eq_zero_of_dz_zero {n : ℕ} {f : Cn n → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hdz : ∀ j : Fin n, dz j (cplx f) 0 = 0) :
    fderiv ℝ f 0 = 0 := by
  have hcplx : HasFDerivAt (cplx f) (Complex.ofRealCLM.comp (fderiv ℝ f 0)) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp 0 hf.hasFDerivAt
  have hbar : ∀ j : Fin n, dzbar j (cplx f) 0 = 0 := fun j => by
    rw [Catlin.Standard.Calculus.MeanValue.dzbar_cplx_eq_conj_dz, hdz j, map_zero]
  ext v
  have hv0 : fderiv ℝ (cplx f) 0 v = 0 := by
    rw [← dzDir_add_dzbarDir v (cplx f) 0, dzDir_eq_sum, dzbarDir_eq_sum]
    simp [hdz, hbar]
  rw [hcplx.fderiv] at hv0
  simpa using congrArg Complex.re hv0

private theorem renStepV {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n} (hST : S_pt.T = T)
    {R R' η : ℝ} (hR1 : 1 < R) (hR2 : R ≤ 2) (hR'1 : 1 ≤ R') (hR'R : R' ≤ R - renCren n T K * η)
    (hw₀_nn : 0 ≤ η) (hη_le : η ≤ renEtaRen n T K)
    {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {Θ : Cn n → Cn n} (hΘ_hol : IsHolPolyMap Θ)
    (hΘ_ct : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ renCren n T K * η)
    (h_maps : Set.MapsTo Θ (polydiscR n R') (polydiscR n R))
    (hP1_Θ : SatisfiesP1 T (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
    (hP2_Θ : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
      SatisfiesP2At T j (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) :
    let R₁_new : Cn n → ℝ := fun z =>
      (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ) z -
        (2 * (z ⟨0, S_pt.n_pos⟩).re +
          ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0)
    ContDiffOn ℝ ∞ R₁_new (polydiscR n R') ∧
    R₁_new 0 = 0 ∧
    fderiv ℝ R₁_new 0 = 0 ∧
    (∀ z ∈ polydiscR n R',
      (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ) z =
        2 * (z ⟨0, S_pt.n_pos⟩).re +
          (∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0) + R₁_new z) ∧
    (∀ α : Fin n → ℕ, α ⟨0, S_pt.n_pos⟩ = 0 → 1 ≤ midxAbs α → midxAbs α ≤ S_pt.T →
      wirt α 0 (cplx R₁_new) 0 = 0) ∧
    (∀ j : Fin n, 1 ≤ j.val → j.val ≤ p → dz j (dzbar j (cplx R₁_new)) 0 = 0) ∧
    (∀ (j : Fin n) (α : Fin n → ℕ), 1 ≤ j.val → j.val ≤ p →
      midxAbs α ≤ S_pt.T - 1 → (∀ i : Fin n, i ≤ j → α i = 0) →
      wirt α 0 (dzbar j (cplx R₁_new)) 0 = 0) ∧
    (∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R',
      ‖wirt α β (cplx R₁_new) z‖ ≤ (renFren n K).B.C (midxAbs α + midxAbs β)) := by
  intro R₁_new
  have hcr_nn : 0 ≤ renCren n T K * η :=
    mul_nonneg (zero_le_one.trans (one_le_renCren n T K)) hw₀_nn
  have hCren_one : renCren n T K * η ≤ 1 := by
    have hcr_pos := lt_of_lt_of_le zero_lt_one (one_le_renCren n T K)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hbd : η ≤ 1 / (2 * ((n : ℝ) + 1) * renCren n T K) :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h1 : renCren n T K * η ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      calc renCren n T K * η
          ≤ renCren n T K * (1 / (2 * ((n : ℝ) + 1) * renCren n T K)) := by gcongr
        _ = 1 / (2 * ((n : ℝ) + 1)) := by field_simp [hcr_pos.ne', hn1_pos.ne']
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hΘ_4_one : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ 1 := hΘ_ct.trans hCren_one
  have hΘ_diff : Differentiable ℂ Θ := hΘ_hol.differentiable
  have hr1_comp_cd : ContDiffOn ℝ ∞ (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ) (polydiscR n R') :=
    sys.smooth_r1.comp (hΘ_diff.differentiableOn.contDiffOn_real (isOpen_polydiscR R') le_rfl) h_maps
  have hR1_cd : ContDiffOn ℝ ∞ R₁_new (polydiscR n R') :=
    hr1_comp_cd.sub ((renQfn_real_contDiff S_pt.n_pos).contDiffOn)
  let qfn : Cn n → ℂ := fun w =>
    2 * ((w ⟨0, S_pt.n_pos⟩).re : ℂ) +
      ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0
  have hq_cd : ContDiffOn ℝ ∞ qfn (polydiscR n R') :=
    (renQfn_contDiff S_pt.n_pos).contDiffOn
  have hcplx_split : cplx R₁_new = cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ) + fun w => (-1 : ℂ) * qfn w := by
    funext w
    have hq_eq : qfn w = ((2 * (w ⟨0, S_pt.n_pos⟩).re +
        ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖w k‖ ^ 2 else 0 : ℝ) : ℂ) := by
      simp only [qfn, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> simp
    simp only [R₁_new, cplx_apply, Pi.add_apply]
    rw [hq_eq]
    push_cast
    ring
  have hwirt_split : ∀ (α β : Fin n → ℕ) {z : Cn n}, z ∈ polydiscR n R' →
      wirt α β (cplx R₁_new) z =
        wirt α β (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) z - wirt α β qfn z := by
    intro α β z hz
    rw [hcplx_split, wirt_add_on α β hr1_comp_cd.cplx (contDiffOn_const.mul hq_cd)
      (isOpen_polydiscR R') (by simp) hz]
    have hcm := congrFun (wirt_const_mul α β (-1 : ℂ) qfn) z
    rw [hcm]
    ring
  have h0R' : (0 : Cn n) ∈ polydiscR n R' := zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one hR'1)
  have hR1_zero : R₁_new 0 = 0 := by
    simp only [R₁_new, hP1_Θ.1, zero_sub]
    simp
  have hR1_dz_zero : ∀ j : Fin n, dz j (cplx R₁_new) 0 = 0 := by
    intro j
    have hdz_w : dz j (cplx R₁_new) 0 = wirt (Pi.single j 1) 0 (cplx R₁_new) 0 := by
      simpa using dz_wirt_on j 0 0 hR1_cd.cplx (isOpen_polydiscR R') (by simp) h0R'
    rw [hdz_w, hwirt_split (Pi.single j 1) 0 h0R']
    have hq_val : wirt (Pi.single j 1) 0 qfn 0 = if j = ⟨0, S_pt.n_pos⟩ then 1 else 0 := by
      have hne0 : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := fun h => by
        have := congrFun h j; simp at this
      have hsingle : (Pi.single j 1 : Fin n → ℕ) = Pi.single ⟨0, S_pt.n_pos⟩ 1 ↔
          j = ⟨0, S_pt.n_pos⟩ := by
        constructor
        · intro h; by_contra hne; have := congrFun h j; simp [Pi.single_eq_of_ne hne] at this
        · rintro rfl; rfl
      rw [renQfn_wirt_at_zero S_pt.n_pos, wirt_two_re_at_zero]
      simp [hne0, hsingle]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
        have := congrFun h k; simp at this
      simp [hne]
    by_cases hj0 : j = ⟨0, S_pt.n_pos⟩
    · subst hj0
      have hdz1 : wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) 0 = 1 := by
        have h := dz_wirt_on ⟨0, S_pt.n_pos⟩ 0 0 hr1_comp_cd.cplx (isOpen_polydiscR R') (by simp) h0R'
        have h' : dz ⟨0, S_pt.n_pos⟩ (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) 0 =
            wirt (Pi.single ⟨0, S_pt.n_pos⟩ 1) 0 (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) 0 := by simpa using h
        rw [← h']
        exact ((satisfiesP1_iff (hn := S_pt.n_pos) T _).mp hP1_Θ).2.1
      rw [hdz1, hq_val]
      simp
    · have hpj : SatisfiesPJ T ⟨0, S_pt.n_pos⟩ (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ) :=
        ((satisfiesP1_iff (hn := S_pt.n_pos) T _).mp hP1_Θ).2.2
      have hsum1 : midxAbs (Pi.single j 1 : Fin n → ℕ) = 1 := by simp [midxAbs]
      have hdz_0 := hpj (Pi.single j 1) (by omega) (by have := S_pt.three_le_T; omega)
        fun i hi => by
          have hi0 : i = ⟨0, S_pt.n_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
          subst hi0
          exact Pi.single_eq_of_ne (Ne.symm hj0) _
      rw [hdz_0, hq_val]
      simp [hj0]
  have hR1_dzero : fderiv ℝ R₁_new 0 = 0 :=
    ren_fderiv_real_eq_zero_of_dz_zero
      ((hR1_cd.contDiffAt ((isOpen_polydiscR R').mem_nhds h0R')).differentiableAt (by simp))
      hR1_dz_zero
  refine ⟨hR1_cd, hR1_zero, hR1_dzero, fun z _ => by dsimp [R₁_new]; ring, ?_, ?_, ?_, ?_⟩
  · intro α hα0 hα1 hαT
    rw [hwirt_split α 0 h0R']
    have hpj := ((satisfiesP1_iff (hn := S_pt.n_pos) T _).mp hP1_Θ).2.2
    have hr_0 : wirt α 0 (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) 0 = 0 :=
      hpj α hα1 (hST ▸ hαT) fun i hi => by
        have : i = ⟨0, S_pt.n_pos⟩ := Fin.ext (Nat.eq_zero_of_le_zero hi)
        subst this; exact hα0
    have hq_0 : wirt α 0 qfn 0 = 0 := by
      have hα_ne : α ≠ 0 := fun h0 => by simp [h0] at hα1
      have hne0 : α ≠ Pi.single ⟨0, S_pt.n_pos⟩ 1 := fun h => by
        have := congrFun h ⟨0, S_pt.n_pos⟩; simp [hα0] at this
      rw [renQfn_wirt_at_zero S_pt.n_pos, wirt_two_re_at_zero]
      simp [hne0, hα_ne]
      refine Finset.sum_eq_zero fun k _ => ?_
      have hne : (0 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
        have := congrFun h k; simp at this
      simp [hne]
    rw [hr_0, hq_0, sub_zero]
  · intro j hj1 hjp
    have hev_dzb : dzbar j (cplx R₁_new) =ᶠ[nhds 0] wirt 0 (Pi.single j 1) (cplx R₁_new) := by
      filter_upwards [(isOpen_polydiscR R').mem_nhds h0R'] with w hw
      simpa using dzbar_wirt_on j 0 0 hR1_cd.cplx (isOpen_polydiscR R') (by simp) hw
    have hdz_w : dz j (wirt 0 (Pi.single j 1) (cplx R₁_new)) 0 =
        wirt (Pi.single j 1) (Pi.single j 1) (cplx R₁_new) 0 := by
      simpa using dz_wirt_on j 0 (Pi.single j 1) hR1_cd.cplx (isOpen_polydiscR R') (by simp) h0R'
    rw [dz_congr_of_eventuallyEq hev_dzb j, hdz_w, hwirt_split (Pi.single j 1) (Pi.single j 1) h0R']
    have hr_1 : wirt (Pi.single j 1) (Pi.single j 1) (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) 0 = 1 := by
      have hev_r : dzbar j (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) =ᶠ[nhds 0]
          wirt 0 (Pi.single j 1) (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) := by
        filter_upwards [(isOpen_polydiscR R').mem_nhds h0R'] with w hw
        simpa using dzbar_wirt_on j 0 0 hr1_comp_cd.cplx (isOpen_polydiscR R') (by simp) hw
      have hdz_r : dz j (wirt 0 (Pi.single j 1) (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))) 0 =
          wirt (Pi.single j 1) (Pi.single j 1) (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) 0 := by
        simpa using dz_wirt_on j 0 (Pi.single j 1) hr1_comp_cd.cplx (isOpen_polydiscR R') (by simp) h0R'
      rw [← hdz_r, ← dz_congr_of_eventuallyEq hev_r j]
      exact (hP2_Θ j hj1 hjp).1
    have hq_1 : wirt (Pi.single j 1) (Pi.single j 1) qfn 0 = 1 := by
      have hne : (Pi.single j 1 : Fin n → ℕ) ≠ 0 := fun h => by
        have := congrFun h j; simp at this
      have hsum1 : (∑ k : Fin n,
          (if 1 ≤ k.val ∧ k.val ≤ p then
            (if (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 then (1 : ℂ) else 0) *
              (if (Pi.single j 1 : Fin n → ℕ) = Pi.single k 1 then 1 else 0)
          else 0)) = 1 := by
        rw [Finset.sum_eq_single j]
        · simp [hj1, hjp]
        · intro k _ hkj
          by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
          · have hne_jk : (Pi.single j 1 : Fin n → ℕ) ≠ Pi.single k 1 := fun h => by
              have := congrFun h j; simp [hkj.symm] at this
            simp [hk, hne_jk]
          · simp [hk]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      rw [renQfn_wirt_at_zero S_pt.n_pos, wirt_two_re_at_zero]
      simp only [hne, ↓reduceIte, zero_add, hsum1]
    rw [hr_1, hq_1, sub_self]
  · intro j α hj1 hjp hαT hα_zero
    by_cases hα0 : midxAbs α = 0
    · have hα_eq : α = 0 := midxAbs_eq_zero_iff hα0
      subst hα_eq
      simp [Catlin.Standard.Calculus.MeanValue.dzbar_cplx_eq_conj_dz, hR1_dz_zero j]
    · have hα1 : 1 ≤ midxAbs α := Nat.pos_of_ne_zero hα0
      rw [← wirt_single_bar_eq, hwirt_split α (unitMidx j) h0R']
      have hr_0 : wirt α (unitMidx j) (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) 0 = 0 := by
        have hlj := ((satisfiesLJ_iff_unitMidx T j _).mp (hP2_Θ j hj1 hjp).2)
        exact hlj α hα1 (by omega) hα_zero
      have hq_0 : wirt α (unitMidx j) qfn 0 = 0 := by
        have hα_ne : α ≠ 0 := fun h => by simp [h] at hα1
        have hj_ne : unitMidx j ≠ 0 := fun h => by
          have := congrFun h j; simp [unitMidx] at this
        rw [renQfn_wirt_at_zero S_pt.n_pos, wirt_two_re_at_zero]
        simp [hα_ne, hj_ne]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : 1 ≤ k.val ∧ k.val ≤ p
        · by_cases hkj : k = j
          · subst hkj
            have hne : α ≠ Pi.single k 1 := fun h => by
              have := congrFun h k
              rw [hα_zero k le_rfl] at this
              simp at this
            simp [hk, hne]
          · have hne : unitMidx j ≠ Pi.single k 1 := fun h => by
              have := congrFun h j
              simp [unitMidx, Ne.symm hkj] at this
            simp [hk, hne]
        · simp [hk]
      rw [hr_0, hq_0, sub_zero]
  · intro α β z hz
    rw [hwirt_split α β hz]
    let m : ℕ := midxAbs α + midxAbs β
    have hΘzR : Θ z ∈ polydiscR n R := h_maps hz
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, S_pt.n_pos⟩, Finset.mem_univ _⟩
    let ρ : ℝ := max 1 (Finset.univ.sup' hne_fin fun s : Fin n => ‖Θ z s‖)
    have hρ1 : 1 ≤ ρ := le_max_left _ _
    have hρR : ρ < R := max_lt hR1 ((Finset.sup'_lt_iff hne_fin).mpr fun s _ => hΘzR s)
    have hΘz_ρ : Θ z ∈ closedPolydiscR n ρ := fun s =>
      (Finset.le_sup' (fun s : Fin n => ‖Θ z s‖) (Finset.mem_univ s)).trans (le_max_right _ _)
    have hρ2 : ρ ≤ 2 := hρR.le.trans hR2
    have hf_bd : ∀ a b : Fin n → ℕ, midxAbs a + midxAbs b ≤ m →
        ‖wirt a b (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) (Θ z)‖ ≤ renKsum K m + 4 * (n : ℝ) + 4 := by
      intro a b hab
      have h1 := norm_wirt_rSys_le hR1 sys (i := ⟨0, S_pt.n_pos⟩) (Or.inl rfl) hρ1 hρR a b hΘz_ρ
      have h2 := le_renKsum K hab
      have hρsq : ρ ^ 2 ≤ 4 := by nlinarith
      have h3 : (n : ℝ) * ρ ^ 2 + 2 * ρ ≤ 4 * (n : ℝ) + 4 := by
        nlinarith [hρsq, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      linarith
    have hz3 : z ∈ closedPolydiscR n 3 := fun s => (hz s).le.trans (by linarith)
    have hMK : ∀ (u : Fin n → ℕ) (r : Fin n), 1 ≤ midxAbs u → midxAbs u ≤ m →
        ‖wirt u 0 (fun y => Θ y r) z‖ ≤ renMhol m := fun u r _ hum =>
      norm_wirt_hol_cauchy hΘ_diff hΘ_4_one hz3 r u (hum.trans (Nat.le_succ m))
    have hMf_nn : 0 ≤ renKsum K m + 4 * (n : ℝ) + 4 := by
      linarith [(renKsum_pos K m).le, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hfdb := Catlin.Cited.faaDiBruno_uniform_norm_le (isOpen_polydiscR R') (isOpen_polydiscR R)
      hΘ_diff.differentiableOn h_maps (sys.smooth_r1.cplx.of_le (by simp))
      (le_rfl : midxAbs α + midxAbs β ≤ m) hz hMf_nn
      (fun a b hab _ => hf_bd a b hab) hMK
    have hmax : max (renMhol m) 1 = renMhol m :=
      max_eq_left ((by norm_num : (1 : ℝ) ≤ 5).trans (five_le_renMhol m))
    rw [hmax] at hfdb
    change ‖wirt α β (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) z‖ ≤
      (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 * (renKsum K m + 4 * (n : ℝ) + 4) *
        (renMhol m) ^ m at hfdb
    have hz2 : z ∈ closedPolydiscR n 2 := fun s => (hz s).le.trans (by linarith)
    have hq_bd := wirt_r1_poly_quad_le (p := p) S_pt.n_pos (by norm_num : (1 : ℝ) ≤ 2) α β hz2
    have hq_bd' : ‖wirt α β qfn z‖ ≤ 4 * (n : ℝ) + 4 := by
      change ‖wirt α β (fun w : Cn n => 2 * ((w ⟨0, S_pt.n_pos⟩).re : ℂ) +
        ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then (‖w k‖ : ℂ) ^ 2 else 0) z‖ ≤ 4 * (n : ℝ) + 4
      linarith
    have htri := norm_sub_le (wirt α β (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) z) (wirt α β qfn z)
    change ‖wirt α β (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ)) z - wirt α β qfn z‖ ≤ renBoundC n K m
    have hcore : (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 * (renKsum K m + 4 * (n : ℝ) + 4) *
          (renMhol m) ^ m ≤
        (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
          max (renKsum K m + 4 * (n : ℝ) + 4) ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) *
          (renMhol m) ^ m := by
      have hmpow : 0 ≤ (renMhol m) ^ m := pow_nonneg ((by norm_num : (0 : ℝ) ≤ 5).trans (five_le_renMhol m)) m
      gcongr
      exact le_max_left _ _
    have hren : renBoundC n K m =
        (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
          max (renKsum K m + 4 * (n : ℝ) + 4) ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) *
          (renMhol m) ^ m + 4 * (n : ℝ) + 4 := rfl
    linarith [htri, hfdb, hcore, hq_bd', hren, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem renStepVI {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n} (hST : S_pt.T = T)
    {R R' η : ℝ} (hR1 : 1 < R) (hR2 : R ≤ 2) (hR'1 : 1 ≤ R') (hR'R : R' ≤ R - renCren n T K * η)
    (hw₀_nn : 0 ≤ η) (hη_le : η ≤ renEtaRen n T K)
    {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {Θ : Cn n → Cn n} (hΘ_hol : IsHolPolyMap Θ)
    (hΘ_ct : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ renCren n T K * η)
    (h_maps : Set.MapsTo Θ (polydiscR n R') (polydiscR n R))
    (hPJ_Θ : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      dz k (cplx (sys.rSys k ∘ Θ)) 0 = 1 ∧ SatisfiesPJ T k (sys.rSys k ∘ Θ)) :
    let Rk_new : Fin n → Cn n → ℝ := fun k z => (sys.rSys k ∘ Θ) z - 2 * (z k).re
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      ContDiffOn ℝ ∞ (Rk_new k) (polydiscR n R')) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ∀ z ∈ polydiscR n R',
      (sys.rSys k ∘ Θ) z = 2 * (z k).re + Rk_new k z) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      ∀ α : Fin n → ℕ, 1 ≤ midxAbs α → midxAbs α ≤ S_pt.T →
        (∀ i : Fin n, i ≤ k → α i = 0) → wirt α 0 (cplx (Rk_new k)) 0 = 0) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → dz k (cplx (Rk_new k)) 0 = 0) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      ∀ (α β : Fin n → ℕ), ∀ z ∈ polydiscR n R',
        ‖wirt α β (cplx (Rk_new k)) z‖ ≤ (renFren n K).B.C (midxAbs α + midxAbs β)) := by
  intro Rk_new
  have hcr_nn : 0 ≤ renCren n T K * η :=
    mul_nonneg (zero_le_one.trans (one_le_renCren n T K)) hw₀_nn
  have hCren_one : renCren n T K * η ≤ 1 := by
    have hcr_pos := lt_of_lt_of_le zero_lt_one (one_le_renCren n T K)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hbd : η ≤ 1 / (2 * ((n : ℝ) + 1) * renCren n T K) :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have h1 : renCren n T K * η ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      calc renCren n T K * η
          ≤ renCren n T K * (1 / (2 * ((n : ℝ) + 1) * renCren n T K)) := by gcongr
        _ = 1 / (2 * ((n : ℝ) + 1)) := by field_simp [hcr_pos.ne', hn1_pos.ne']
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h3 : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hΘ_4_one : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ 1 := hΘ_ct.trans hCren_one
  have hΘ_diff : Differentiable ℂ Θ := hΘ_hol.differentiable
  have h0R' : (0 : Cn n) ∈ polydiscR n R' := zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one hR'1)
  have hrk_cd : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      ContDiffOn ℝ ∞ (sys.rSys k ∘ Θ) (polydiscR n R') := fun k hkp hkμ =>
    (sys.smooth_rk k hkp hkμ).comp
      (hΘ_diff.differentiableOn.contDiffOn_real (isOpen_polydiscR R') le_rfl) h_maps
  have h2re_real_cd : ∀ k : Fin n, ContDiff ℝ ∞ (fun w : Cn n => 2 * (w k).re) := fun k =>
    contDiff_const.mul (Complex.reCLM.contDiff.comp
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  have h2re_cplx_cd : ∀ k : Fin n, ContDiff ℝ ∞ (fun w : Cn n => 2 * ((w k).re : ℂ)) := fun k => by
    have heq : (fun w : Cn n => 2 * ((w k).re : ℂ)) = (fun w => w k) + (fun w => conj (w k)) :=
      funext fun w => by apply Complex.ext <;> (simp [Complex.ofReal_re, Complex.ofReal_im]; try ring)
    rw [heq]
    exact ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.add
      (Complex.conjCLE.contDiff.comp
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff)
  have hsplit : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      ∀ (α β : Fin n → ℕ) {z : Cn n}, z ∈ polydiscR n R' →
        wirt α β (cplx (Rk_new k)) z =
          wirt α β (cplx (sys.rSys k ∘ Θ)) z - wirt α β (fun w : Cn n => 2 * ((w k).re : ℂ)) z := by
    intro k hkp hkμ α β z hz
    have hc : cplx (Rk_new k) =
        cplx (sys.rSys k ∘ Θ) + fun w : Cn n => (-1 : ℂ) * (2 * ((w k).re : ℂ)) := by
      funext w; simp only [Rk_new, cplx_apply, Pi.add_apply]; push_cast; ring
    rw [hc, wirt_add_on α β (hrk_cd k hkp hkμ).cplx
      (contDiffOn_const.mul (h2re_cplx_cd k).contDiffOn) (isOpen_polydiscR R') (by simp) hz]
    rw [congrFun (wirt_const_mul α β (-1 : ℂ) (fun w : Cn n => 2 * ((w k).re : ℂ))) z]
    ring
  refine ⟨fun k hkp hkμ => (hrk_cd k hkp hkμ).sub (h2re_real_cd k).contDiffOn,
    fun k _ _ z _ => by dsimp [Rk_new]; ring, ?_, ?_, ?_⟩
  · intro k hkp hkμ α hα1 hαT hα_zero
    rw [hsplit k hkp hkμ α 0 h0R']
    have hr0 := (hPJ_Θ k hkp hkμ).2 α hα1 (hST ▸ hαT) hα_zero
    have hne : α ≠ Pi.single k 1 := fun h => by
      have := congrFun h k; rw [hα_zero k le_rfl] at this; simp at this
    have hα_ne : α ≠ 0 := fun h => by simp [h] at hα1
    have hq0 : wirt α 0 (fun w : Cn n => 2 * ((w k).re : ℂ)) 0 = 0 := by
      simp [wirt_two_re_at_zero, hne, hα_ne]
    rw [hr0, hq0, sub_zero]
  · intro k hkp hkμ
    have hcd : ContDiffOn ℝ ∞ (cplx (Rk_new k)) (polydiscR n R') :=
      ((hrk_cd k hkp hkμ).sub (h2re_real_cd k).contDiffOn).cplx
    have hdz_w : dz k (cplx (Rk_new k)) 0 = wirt (Pi.single k 1) 0 (cplx (Rk_new k)) 0 := by
      simpa using dz_wirt_on k 0 0 hcd (isOpen_polydiscR R') (by simp) h0R'
    rw [hdz_w, hsplit k hkp hkμ (Pi.single k 1) 0 h0R']
    have hdz1 : wirt (Pi.single k 1) 0 (cplx (sys.rSys k ∘ Θ)) 0 = 1 := by
      have h := dz_wirt_on k 0 0 (hrk_cd k hkp hkμ).cplx (isOpen_polydiscR R') (by simp) h0R'
      have h' : dz k (cplx (sys.rSys k ∘ Θ)) 0 =
          wirt (Pi.single k 1) 0 (cplx (sys.rSys k ∘ Θ)) 0 := by simpa using h
      rw [← h']
      exact (hPJ_Θ k hkp hkμ).1
    have hq1 : wirt (Pi.single k 1) 0 (fun w : Cn n => 2 * ((w k).re : ℂ)) 0 = 1 := by
      simp [wirt_two_re_at_zero]
    rw [hdz1, hq1, sub_self]
  · intro k hkp hkμ α β z hz
    rw [hsplit k hkp hkμ α β hz]
    let m : ℕ := midxAbs α + midxAbs β
    have hΘzR : Θ z ∈ polydiscR n R := h_maps hz
    have hne_fin : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, S_pt.n_pos⟩, Finset.mem_univ _⟩
    let ρ : ℝ := max 1 (Finset.univ.sup' hne_fin fun s : Fin n => ‖Θ z s‖)
    have hρ1 : 1 ≤ ρ := le_max_left _ _
    have hρR : ρ < R := max_lt hR1 ((Finset.sup'_lt_iff hne_fin).mpr fun s _ => hΘzR s)
    have hΘz_ρ : Θ z ∈ closedPolydiscR n ρ := fun s =>
      (Finset.le_sup' (fun s : Fin n => ‖Θ z s‖) (Finset.mem_univ s)).trans (le_max_right _ _)
    have hρ2 : ρ ≤ 2 := hρR.le.trans hR2
    have hf_bd : ∀ a b : Fin n → ℕ, midxAbs a + midxAbs b ≤ m →
        ‖wirt a b (cplx (sys.rSys k)) (Θ z)‖ ≤ renKsum K m + 4 * (n : ℝ) + 4 := by
      intro a b hab
      have h1 := norm_wirt_rSys_le hR1 sys (Or.inr ⟨hkp, hkμ⟩) hρ1 hρR a b hΘz_ρ
      have h2 := le_renKsum K hab
      have hρsq : ρ ^ 2 ≤ 4 := by nlinarith
      have h3 : (n : ℝ) * ρ ^ 2 + 2 * ρ ≤ 4 * (n : ℝ) + 4 := by
        have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith [hρsq, hn0]
      linarith
    have hz3 : z ∈ closedPolydiscR n 3 := fun s => (hz s).le.trans (by linarith)
    have hMK : ∀ (u : Fin n → ℕ) (r : Fin n), 1 ≤ midxAbs u → midxAbs u ≤ m →
        ‖wirt u 0 (fun y => Θ y r) z‖ ≤ renMhol m := fun u r _ hum =>
      norm_wirt_hol_cauchy hΘ_diff hΘ_4_one hz3 r u (hum.trans (Nat.le_succ m))
    have hMf_nn : 0 ≤ renKsum K m + 4 * (n : ℝ) + 4 := by
      linarith [(renKsum_pos K m).le, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hfdb := Catlin.Cited.faaDiBruno_uniform_norm_le (isOpen_polydiscR R') (isOpen_polydiscR R)
      hΘ_diff.differentiableOn h_maps ((sys.smooth_rk k hkp hkμ).cplx.of_le (by simp))
      (le_rfl : midxAbs α + midxAbs β ≤ m) hz hMf_nn
      (fun a b hab _ => hf_bd a b hab) hMK
    have hmax : max (renMhol m) 1 = renMhol m :=
      max_eq_left ((by norm_num : (1 : ℝ) ≤ 5).trans (five_le_renMhol m))
    rw [hmax] at hfdb
    change ‖wirt α β (cplx (sys.rSys k ∘ Θ)) z‖ ≤
      (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 * (renKsum K m + 4 * (n : ℝ) + 4) *
        (renMhol m) ^ m at hfdb
    have hz2 : z ∈ closedPolydiscR n 2 := fun s => (hz s).le.trans (by linarith)
    have hq_bd := norm_wirt_two_re_le k (by norm_num : (1 : ℝ) ≤ 2) α β hz2
    have htri := norm_sub_le (wirt α β (cplx (sys.rSys k ∘ Θ)) z)
      (wirt α β (fun w : Cn n => 2 * ((w k).re : ℂ)) z)
    change ‖wirt α β (cplx (sys.rSys k ∘ Θ)) z -
      wirt α β (fun w : Cn n => 2 * ((w k).re : ℂ)) z‖ ≤ renBoundC n K m
    have hcore : (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 * (renKsum K m + 4 * (n : ℝ) + 4) *
          (renMhol m) ^ m ≤
        (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
          max (renKsum K m + 4 * (n : ℝ) + 4) ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) *
          (renMhol m) ^ m := by
      have hmpow : 0 ≤ (renMhol m) ^ m := pow_nonneg ((by norm_num : (0 : ℝ) ≤ 5).trans (five_le_renMhol m)) m
      gcongr
      exact le_max_left _ _
    have hren : renBoundC n K m =
        (Catlin.Cited.faaDiBrunoBound n m : ℝ) ^ 2 *
          max (renKsum K m + 4 * (n : ℝ) + 4) ((n : ℝ) * (2 : ℝ) ^ m * renMhol m * renKsum K m) *
          (renMhol m) ^ m + 4 * (n : ℝ) + 4 := rfl
    linarith [htri, hfdb, hcore, hq_bd, hren, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem renStepIX {n : ℕ} {S_pt : StandingData n} {K : ConstPackage}
    {R R' : ℝ} {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {Θ ΘInv : Cn n → Cn n} (hΘ_hol : IsHolPolyMap Θ) (hΘInv_hol : IsHolPolyMap ΘInv)
    (hΘ_L : Function.LeftInverse ΘInv Θ) (hΘ_R : Function.RightInverse ΘInv Θ)
    (h_maps : Set.MapsTo Θ (polydiscR n R') (polydiscR n R)) :
    (∀ (i k : Fin n), 1 ≤ i.val → i.val < μ →
      (k.val = 0 ∨ (p + 1 ≤ k.val ∧ k.val < μ)) → k < i →
      ∀ z ∈ polydiscR n R', (VField.pullback Θ (sys.L i)).apply (cplx (sys.rSys k ∘ Θ)) z = 0) ∧
    (∀ (i j : Fin n), 1 ≤ j.val → j.val ≤ p → 1 ≤ i.val → i.val < μ → i ≠ j →
      ∀ z ∈ polydiscR n R',
        CVField.ddbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
          (CVField.ofHol (VField.pullback Θ (sys.L i)))
          (CVField.ofBar (VField.pullback Θ (sys.L j))) z = 0) := by
  have hΘ_diff : Differentiable ℂ Θ := hΘ_hol.differentiable
  have hΘInv_diff : Differentiable ℂ ΘInv := hΘInv_hol.differentiable
  have hΘ_bi_univ : IsBiholomorphOn Θ Set.univ Set.univ :=
    ⟨isOpen_univ, isOpen_univ, hΘ_diff.differentiableOn, Set.mapsTo_univ _ _,
      ΘInv, hΘInv_diff.differentiableOn, Set.mapsTo_univ _ _,
      fun w _ => hΘ_L w, fun z _ => hΘ_R z⟩
  have hbi := (hΘ_bi_univ.restr_source (isOpen_polydiscR R') (Set.subset_univ _)).2.2
  refine ⟨fun i k _ _ hk hki z hz => ?_, fun i j hj1 hjp hi1 hiμ hij z hz => ?_⟩
  · have hrk_cd : ContDiffOn ℝ ∞ (cplx (sys.rSys k)) (polydiscR n R) := by
      rcases hk with hk0 | ⟨hkp, hkμ⟩
      · have heq : k = ⟨0, S_pt.n_pos⟩ := Fin.ext hk0
        subst heq; exact sys.smooth_r1.cplx
      · exact (sys.smooth_rk k hkp hkμ).cplx
    have hrk_at : DifferentiableAt ℝ (cplx (sys.rSys k)) (Θ z) :=
      (hrk_cd.contDiffAt ((isOpen_polydiscR R).mem_nhds (h_maps hz))).differentiableAt (by simp)
    have hpb := VField.pullback_apply hbi (sys.L i) hz hrk_at
    change (VField.pullback Θ (sys.L i)).apply (cplx (sys.rSys k) ∘ Θ) z =
      (sys.L i).apply (cplx (sys.rSys k)) (Θ z) at hpb
    change (VField.pullback Θ (sys.L i)).apply (cplx (sys.rSys k) ∘ Θ) z = 0
    rw [hpb]
    exact sys.cl_ix_tang i k ‹_› ‹_› hk hki (Θ z) (h_maps hz)
  · have hr1_c2 : ContDiffAt ℝ 2 (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) (Θ z) :=
      (sys.smooth_r1.cplx.contDiffAt ((isOpen_polydiscR R).mem_nhds (h_maps hz))).of_le (by simp)
    have hpb := CVField.pullback_ddbar hbi
      (CVField.ofHol (sys.L i)) (CVField.ofBar (sys.L j)) hz hr1_c2
    rw [CVField.pullback_ofHol, CVField.pullback_ofBar] at hpb
    change CVField.ddbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩) ∘ Θ)
        (CVField.ofHol (VField.pullback Θ (sys.L i)))
        (CVField.ofBar (VField.pullback Θ (sys.L j))) z = 0
    rw [hpb]
    exact sys.cl_ix_orth i j hj1 hjp hi1 hiμ hij (Θ z) (h_maps hz)

private theorem ren_evalListDdbar_contDiffOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℂ} (hf : ContDiffOn ℝ ∞ f U)
    {Ls : _root_.List (CVField n)} (hLs : ∀ L ∈ Ls, L.SmoothOn U) :
    ContDiffOn ℝ ∞ (C84.evalListDdbar f Ls) U := by
  induction Ls with
  | nil => exact contDiffOn_const
  | cons L rest ih =>
    rcases rest with _ | ⟨M, tail⟩
    · exact contDiffOn_const
    · rcases tail with _ | ⟨N, tail'⟩
      · exact Catlin.Standard.Holomorphic.CVField.SmoothOn.ddbar_contDiffOn
          hU hf (hLs L (by simp)) (hLs M (by simp))
      · have hlen : 2 ≤ (M :: N :: tail').length := by simp
        rw [C84.evalListDdbar_cons_of_two_le f L hlen]
        exact (hLs L (by simp)).apply_contDiffOn hU
          (ih fun X hX => hLs X (_root_.List.mem_cons_of_mem L hX))

private theorem ren_evalListDdbar_wirt_le {n : ℕ} {S_pt : StandingData n} {K : ConstPackage}
    {R : ℝ} (hR1 : 1 < R) {p μ : ℕ} (sys : Tracked R S_pt K p μ) :
    ∀ (l : ℕ) (Ls : _root_.List (CVField n)), 2 ≤ l → Ls.length = l →
      (∀ X ∈ Ls, ∃ j : Fin n, 1 ≤ j.val ∧ j.val < μ ∧
        (X = CVField.ofHol (sys.L j) ∨ X = CVField.ofBar (sys.L j))) →
      ∀ (m : ℕ) (α β : Fin n → ℕ), midxAbs α + midxAbs β ≤ m →
        ∀ z ∈ closedPolydiscR n 1,
          ‖wirt α β (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) Ls) z‖ ≤
            renEvalListBound n K l m := by
  intro l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    intro Ls hl2 hlen hLs m α β hαβ z hz
    have hsub1 : closedPolydiscR n 1 ⊆ polydiscR n R :=
      fun w hw => closedPolydiscR_subset_polydiscR_of_lt hR1 hw
    have hzR : z ∈ polydiscR n R := hsub1 hz
    have hSmooth : ∀ X ∈ Ls, X.SmoothOn (polydiscR n R) := fun X hX => by
      obtain ⟨j, hj1, hjμ, rfl | rfl⟩ := hLs X hX
      · exact ⟨sys.smooth_Lk j hj1 hjμ, contDiffOn_const⟩
      · exact ⟨contDiffOn_const, sys.smooth_Lk j hj1 hjμ⟩
    have hX_bd : ∀ X ∈ Ls, ∀ (r : Fin n) (a b : Fin n → ℕ),
        midxAbs a + midxAbs b ≤ m →
          ‖wirt a b (X.hol.coeff r) z‖ ≤ renKsum K m ∧
          ‖wirt a b (X.bar.coeff r) z‖ ≤ renKsum K m := by
      intro X hX r a b hab
      obtain ⟨j, hj1, hjμ, rfl | rfl⟩ := hLs X hX
      · refine ⟨(sys.cl_vii j r hj1 hjμ a b z hzR).trans (le_renKsum K hab), ?_⟩
        change ‖wirt a b (fun _ : Cn n => (0 : ℂ)) z‖ ≤ renKsum K m
        rw [wirt_zero_fn_all, norm_zero]
        exact (renKsum_pos K m).le
      · refine ⟨?_, (sys.cl_vii j r hj1 hjμ a b z hzR).trans (le_renKsum K hab)⟩
        change ‖wirt a b (fun _ : Cn n => (0 : ℂ)) z‖ ≤ renKsum K m
        rw [wirt_zero_fn_all, norm_zero]
        exact (renKsum_pos K m).le
    have hX_cd : ∀ X ∈ Ls, ∀ r : Fin n,
        ContDiffOn ℝ ∞ (X.hol.coeff r) (polydiscR n R) ∧
        ContDiffOn ℝ ∞ (X.bar.coeff r) (polydiscR n R) := fun X hX r =>
      ⟨(VField.contDiffOn_iff_coeff X.hol (polydiscR n R)).mp (hSmooth X hX).1 r,
       (VField.contDiffOn_iff_coeff X.bar (polydiscR n R)).mp (hSmooth X hX).2 r⟩
    match Ls with
    | [] => simp at hlen; omega
    | [_] => simp at hlen; omega
    | [X, Y] =>
      have hl_eq : l = 2 := by simpa using hlen.symm
      subst hl_eq
      rw [C84.evalListDdbar_pair]
      have hlevi_bd : ∀ A B : CVField n, A ∈ [X, Y] → B ∈ [X, Y] →
          ‖wirt α β (fun w => leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (A.hol w) (B.bar w)) z‖ ≤
            (n : ℝ) ^ 2 * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 := by
        intro A B hA hB
        have hterm_cd : ∀ j k : Fin n,
            ContDiffOn ℝ ∞ (fun w =>
              dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                A.hol.coeff j w * conj (B.bar.coeff k w)) (polydiscR n R) := fun j k =>
          (((sys.smooth_r1.cplx.dzbar (isOpen_polydiscR R) k).dz (isOpen_polydiscR R) j).mul
            (hX_cd A hA j).1).mul
            (Complex.conjCLE.contDiff.comp_contDiffOn (hX_cd B hB k).2)
        have hlevi_eq : (fun w => leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (A.hol w) (B.bar w)) =
            fun w => ∑ j : Fin n, ∑ k : Fin n,
              dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                (A.hol.coeff j w * conj (B.bar.coeff k w)) := by
          funext w
          simp only [leviAt_def, VField.coeff_apply, mul_assoc]
        rw [hlevi_eq, wirt_sum_on α β Finset.univ (fun j _ => ContDiffOn.sum fun k _ => by
          simpa [mul_assoc] using hterm_cd j k) (isOpen_polydiscR R) (by simp) hzR]
        have hsum_j : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            ‖wirt α β (fun w => ∑ k : Fin n,
              dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                (A.hol.coeff j w * conj (B.bar.coeff k w))) z‖ ≤
              (n : ℝ) * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 := by
          intro j _
          rw [wirt_sum_on α β Finset.univ (fun k _ => by
            simpa [mul_assoc] using hterm_cd j k) (isOpen_polydiscR R) (by simp) hzR]
          have hsum_k : ∀ k ∈ (Finset.univ : Finset (Fin n)),
              ‖wirt α β (fun w => dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                (A.hol.coeff j w * conj (B.bar.coeff k w))) z‖ ≤
                (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 := by
            intro k _
            have hM1_nn : 0 ≤ renKsum K (m + 2) + (n : ℝ) + 2 := by
              linarith [(renKsum_pos K (m + 2)).le, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
            have hM2_nn : 0 ≤ (2 : ℝ) ^ m * renKsum K m * renKsum K m := by
              have := (renKsum_pos K m).le
              positivity
            have hf1 : ∀ u v : Fin n → ℕ, midxAbs u + midxAbs v ≤ m →
                ‖wirt u v (dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)))) z‖ ≤
                  renKsum K (m + 2) + (n : ℝ) + 2 := by
              intro u v huv
              have hdzb_cd : ContDiffOn ℝ ∞ (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) (polydiscR n R) :=
                sys.smooth_r1.cplx.dzbar (isOpen_polydiscR R) k
              rw [wirt_dz_on j u v hdzb_cd (isOpen_polydiscR R) (by simp) hzR,
                wirt_dzbar_on k (u + Pi.single j 1) v sys.smooth_r1.cplx (isOpen_polydiscR R) (by simp) hzR]
              have hord : midxAbs (u + Pi.single j 1) + midxAbs (v + Pi.single k 1) ≤ m + 2 := by
                rw [midxAbs_add_single_one, midxAbs_add_single_one]
                omega
              have h1 := norm_wirt_rSys_le hR1 sys (i := ⟨0, S_pt.n_pos⟩) (Or.inl rfl) le_rfl hR1
                (u + Pi.single j 1) (v + Pi.single k 1) hz
              have h2 := le_renKsum K hord
              linarith
            have hf2 : ∀ u v : Fin n → ℕ, midxAbs u + midxAbs v ≤ m →
                ‖wirt u v (fun w => A.hol.coeff j w * conj (B.bar.coeff k w)) z‖ ≤
                  (2 : ℝ) ^ m * renKsum K m * renKsum K m := by
              intro u v huv
              have hm0 := (renKsum_pos K m).le
              have hc_cd : ContDiffOn ℝ ∞ (fun w => conj (B.bar.coeff k w)) (polydiscR n R) :=
                Complex.conjCLE.contDiff.comp_contDiffOn (hX_cd B hB k).2
              exact (norm_wirt_mul_le (isOpen_polydiscR R) (hX_cd A hA j).1 hc_cd hm0 hm0 hzR
                (fun u' v' hu' => (hX_bd A hA j u' v' (hu'.trans huv)).1)
                (fun u' v' hu' => by
                  rw [wirt_conj_on u' v' (hX_cd B hB k).2 (isOpen_polydiscR R) (by simp) hzR,
                    Complex.norm_conj]
                  have hu'_comm : midxAbs v' + midxAbs u' ≤ m := by
                    rw [add_comm]; exact hu'.trans huv
                  exact (hX_bd B hB k v' u' hu'_comm).2)
                le_rfl).trans (by
                  have hpow : (2 : ℝ) ^ (midxAbs u + midxAbs v) ≤ (2 : ℝ) ^ m :=
                    pow_le_pow_right₀ (by norm_num) huv
                  gcongr)
            have hprod_bd := norm_wirt_mul_le (isOpen_polydiscR R)
              ((sys.smooth_r1.cplx.dzbar (isOpen_polydiscR R) k).dz (isOpen_polydiscR R) j)
              ((hX_cd A hA j).1.mul (Complex.conjCLE.contDiff.comp_contDiffOn (hX_cd B hB k).2))
              hM1_nn hM2_nn hzR hf1 hf2 hαβ
            have hpow4 : (2 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) *
                  ((2 : ℝ) ^ m * renKsum K m * renKsum K m) =
                (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 := by
              have h24 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
                rw [← mul_pow]; norm_num
              calc (2 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) *
                    ((2 : ℝ) ^ m * renKsum K m * renKsum K m)
                  = ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * (renKsum K (m + 2) + (n : ℝ) + 2) *
                      (renKsum K m * renKsum K m) := by ring
                _ = (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 := by
                      rw [h24, sq]
            exact hprod_bd.trans_eq hpow4
          calc ‖∑ k : Fin n, wirt α β (fun w => dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                  (A.hol.coeff j w * conj (B.bar.coeff k w))) z‖
              ≤ ∑ k : Fin n, ‖wirt α β (fun w => dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                  (A.hol.coeff j w * conj (B.bar.coeff k w))) z‖ := norm_sum_le _ _
            _ ≤ ∑ _k : Fin n, (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 :=
                Finset.sum_le_sum hsum_k
            _ = (n : ℝ) * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 := by
                simp [Finset.sum_const, nsmul_eq_mul]; ring
        calc ‖∑ j : Fin n, wirt α β (fun w => ∑ k : Fin n,
                dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                  (A.hol.coeff j w * conj (B.bar.coeff k w))) z‖
            ≤ ∑ j : Fin n, ‖wirt α β (fun w => ∑ k : Fin n,
                dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                  (A.hol.coeff j w * conj (B.bar.coeff k w))) z‖ := norm_sum_le _ _
          _ ≤ ∑ _j : Fin n, (n : ℝ) * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 :=
              Finset.sum_le_sum hsum_j
          _ = (n : ℝ) ^ 2 * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hdd_eq : CVField.ddbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) X Y =
          (fun w => leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (X.hol w) (Y.bar w)) +
            fun w => (-1 : ℂ) * leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (Y.hol w) (X.bar w) := by
        funext w; simp [CVField.ddbar]; ring
      have hlevi_cd : ∀ A B : CVField n, A ∈ [X, Y] → B ∈ [X, Y] →
          ContDiffOn ℝ ∞ (fun w => leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (A.hol w) (B.bar w))
            (polydiscR n R) := fun A B hA hB => by
        have hsum_eq : (fun w => leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (A.hol w) (B.bar w)) =
            fun w => ∑ j : Fin n, ∑ k : Fin n,
              dz j (dzbar k (cplx (sys.rSys ⟨0, S_pt.n_pos⟩))) w *
                A.hol.coeff j w * conj (B.bar.coeff k w) := by
          funext w; simp only [leviAt_def, VField.coeff_apply]
        rw [hsum_eq]
        exact ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ =>
          (((sys.smooth_r1.cplx.dzbar (isOpen_polydiscR R) k).dz (isOpen_polydiscR R) j).mul
            (hX_cd A hA j).1).mul
            (Complex.conjCLE.contDiff.comp_contDiffOn (hX_cd B hB k).2)
      rw [hdd_eq, wirt_add_on α β (hlevi_cd X Y (by simp) (by simp))
        (contDiffOn_const.mul (hlevi_cd Y X (by simp) (by simp))) (isOpen_polydiscR R) (by simp) hzR,
        congrFun (wirt_const_mul α β (-1 : ℂ) _) z]
      have hneg : ‖(-1 : ℂ) * wirt α β (fun w => leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (Y.hol w) (X.bar w)) z‖ ≤
          (n : ℝ) ^ 2 * (4 : ℝ) ^ m * (renKsum K (m + 2) + (n : ℝ) + 2) * (renKsum K m) ^ 2 := by
        rw [norm_mul, norm_neg, norm_one, one_mul]
        exact hlevi_bd Y X (by simp) (by simp)
      have htri := (norm_add_le
          (wirt α β (fun w => leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (X.hol w) (Y.bar w)) z)
          ((-1 : ℂ) * wirt α β (fun w => leviAt (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) w (Y.hol w) (X.bar w)) z)).trans
        (add_le_add (hlevi_bd X Y (by simp) (by simp)) hneg)
      unfold renEvalListBound
      linarith
    | L :: M :: N :: tail' =>
      let rest := M :: N :: tail'
      have hrest_len : 2 ≤ rest.length := by simp [rest]
      have hl_succ : l = rest.length + 1 := by simpa [rest] using hlen.symm
      obtain ⟨l', hl'⟩ : ∃ l', l = l' + 3 := ⟨l - 3, by simp at hlen; omega⟩
      have hrest_l : rest.length = l' + 2 := by omega
      have hh_cd : ContDiffOn ℝ ∞ (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) rest)
          (polydiscR n R) :=
        ren_evalListDdbar_contDiffOn (isOpen_polydiscR R) sys.smooth_r1.cplx
          fun X hX => hSmooth X (_root_.List.mem_cons_of_mem L hX)
      have hih_wirt : ∀ (u v : Fin n → ℕ), midxAbs u + midxAbs v ≤ m + 1 →
          ‖wirt u v (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) rest) z‖ ≤
            renEvalListBound n K (l' + 2) (m + 1) := fun u v huv =>
        ih (l' + 2) (by omega) rest (by omega) hrest_l
          (fun X hX => hLs X (_root_.List.mem_cons_of_mem L hX)) (m + 1) u v huv z hz
      rw [C84.evalListDdbar_cons_of_two_le _ L hrest_len]
      obtain ⟨a, ha1, haμ, hL_hol | hL_bar⟩ := hLs L (by simp)
      · subst hL_hol
        rw [CVField.apply_ofHol]
        have hLa_cd : ∀ j : Fin n, ContDiffOn ℝ ∞ ((sys.L a).coeff j) (polydiscR n R) := fun j =>
          (VField.contDiffOn_iff_coeff (sys.L a) (polydiscR n R)).mp (sys.smooth_Lk a ha1 haμ) j
        have happ_eq : (sys.L a).apply (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) rest) =
            fun w => ∑ j : Fin n, (sys.L a).coeff j w *
              dz j (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) rest) w :=
          funext fun w => rfl
        rw [happ_eq, wirt_sum_on α β Finset.univ
          (fun j _ => (hLa_cd j).mul (hh_cd.dz (isOpen_polydiscR R) j))
          (isOpen_polydiscR R) (by simp) hzR]
        have hterm_bd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            ‖wirt α β (fun w => (sys.L a).coeff j w *
                dz j (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) rest) w) z‖ ≤
              (2 : ℝ) ^ m * renKsum K m * renEvalListBound n K (l' + 2) (m + 1) := by
          intro j _
          have hm1 := (renKsum_pos K m).le
          have hm2 := renEvalListBound_nonneg n K (l' + 2) (m + 1)
          refine norm_wirt_mul_le (isOpen_polydiscR R) (hLa_cd j) (hh_cd.dz (isOpen_polydiscR R) j)
            hm1 hm2 hzR
            (fun u v huv => (sys.cl_vii a j ha1 haμ u v z hzR).trans (le_renKsum K huv))
            (fun u v huv => by
              rw [wirt_dz_on j u v hh_cd (isOpen_polydiscR R) (by simp) hzR]
              have hord : midxAbs (u + Pi.single j 1) + midxAbs v ≤ m + 1 := by
                rw [midxAbs_add_single_one]; omega
              exact hih_wirt (u + Pi.single j 1) v hord)
            hαβ
        have hsum_le := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        rw [hl']
        unfold renEvalListBound
        have hnn : 0 ≤ (n : ℝ) * ((2 : ℝ) ^ m * renKsum K m * renEvalListBound n K (l' + 2) (m + 1)) := by
          have := (renKsum_pos K m).le
          have := renEvalListBound_nonneg n K (l' + 2) (m + 1)
          positivity
        linarith
      · subst hL_bar
        rw [CVField.apply_ofBar]
        have hLa_cd : ∀ j : Fin n, ContDiffOn ℝ ∞ ((sys.L a).coeff j) (polydiscR n R) := fun j =>
          (VField.contDiffOn_iff_coeff (sys.L a) (polydiscR n R)).mp (sys.smooth_Lk a ha1 haμ) j
        have hbar_cd : ∀ j : Fin n, ContDiffOn ℝ ∞ (fun w => conj ((sys.L a).coeff j w)) (polydiscR n R) :=
          fun j => Complex.conjCLE.contDiff.comp_contDiffOn (hLa_cd j)
        have happ_eq : (sys.L a).applyBar (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) rest) =
            fun w => ∑ j : Fin n, conj ((sys.L a).coeff j w) *
              dzbar j (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) rest) w :=
          funext fun w => VField.applyBar_def _ _ _
        rw [happ_eq, wirt_sum_on α β Finset.univ
          (fun j _ => (hbar_cd j).mul (hh_cd.dzbar (isOpen_polydiscR R) j))
          (isOpen_polydiscR R) (by simp) hzR]
        have hterm_bd : ∀ j ∈ (Finset.univ : Finset (Fin n)),
            ‖wirt α β (fun w => conj ((sys.L a).coeff j w) *
                dzbar j (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) rest) w) z‖ ≤
              (2 : ℝ) ^ m * renKsum K m * renEvalListBound n K (l' + 2) (m + 1) := by
          intro j _
          have hm1 := (renKsum_pos K m).le
          have hm2 := renEvalListBound_nonneg n K (l' + 2) (m + 1)
          refine norm_wirt_mul_le (isOpen_polydiscR R)
            (hbar_cd j)
            (hh_cd.dzbar (isOpen_polydiscR R) j)
            hm1 hm2 hzR
            (fun u v huv => by
              rw [wirt_conj_on u v (hLa_cd j) (isOpen_polydiscR R) (by simp) hzR, Complex.norm_conj]
              have huv' : midxAbs v + midxAbs u ≤ m := by rw [add_comm]; exact huv
              exact (sys.cl_vii a j ha1 haμ v u z hzR).trans (le_renKsum K huv'))
            (fun u v huv => by
              rw [wirt_dzbar_on j u v hh_cd (isOpen_polydiscR R) (by simp) hzR]
              have hord : midxAbs u + midxAbs (v + Pi.single j 1) ≤ m + 1 := by
                rw [midxAbs_add_single_one]; omega
              exact hih_wirt u (v + Pi.single j 1) hord)
            hαβ
        have hsum_le := (norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
        rw [hl']
        unfold renEvalListBound
        have hnn : 0 ≤ (n : ℝ) * ((2 : ℝ) ^ m * renKsum K m * renEvalListBound n K (l' + 2) (m + 1)) := by
          have := (renKsum_pos K m).le
          have := renEvalListBound_nonneg n K (l' + 2) (m + 1)
          positivity
        linarith

private theorem ren_word_length_eq_sum_countIdx {n : ℕ} (p : ℕ) (k : Fin n) :
    ∀ u : C84.Word n, (∀ x ∈ u, p + 1 ≤ x.1.val ∧ x.1 ≤ k) →
      (u.length : ℝ) = ∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then (u.countIdx μ : ℝ) else 0 := by
  intro u
  induction u with
  | nil =>
    intro _
    simp [C84.Word.countIdx]
  | cons x tl ih =>
    intro hx
    have hx_mem : p + 1 ≤ x.1.val ∧ x.1 ≤ k := hx x (by simp)
    have htl := ih fun y hy => hx y (_root_.List.mem_cons_of_mem x hy)
    have hcnt_step : ∀ μ : Fin n,
        ((C84.Word.countIdx (x :: tl) μ : ℕ) : ℝ) =
          (C84.Word.countIdx tl μ : ℝ) + if x.1 = μ then 1 else 0 := fun μ => by
      unfold C84.Word.countIdx
      rw [_root_.List.filter_cons]
      by_cases hxm : x.1 = μ
      · simp [hxm, Nat.cast_add]
      · simp [hxm]
    rw [_root_.List.length_cons, Nat.cast_add, Nat.cast_one, htl]
    have hsum_step : (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then (C84.Word.countIdx (x :: tl) μ : ℝ) else 0) =
        (∑ μ : Fin n, if p + 1 ≤ μ.val ∧ μ ≤ k then (C84.Word.countIdx tl μ : ℝ) else 0) +
          ∑ μ : Fin n, if x.1 = μ then (if p + 1 ≤ μ.val ∧ μ ≤ k then 1 else 0) else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hcnt_step μ]
      split_ifs <;> ring
    rw [hsum_step]
    congr 1
    rw [Finset.sum_eq_single x.1]
    · simp [hx_mem.1, hx_mem.2]
    · intro μ _ hμ; simp [hμ.symm]
    · intro hmem; exact (hmem (Finset.mem_univ x.1)).elim

private theorem ren_word_length_le_T {n T q p μ : ℕ} {Λ : _root_.List ℝ}
    (hΛ_mem : Λ ∈ GammaPrime n q T) (hΛ_len : Λ.length = μ)
    {k : Fin n} (hkμ : k.val < μ) {w : C84.Word n}
    (hα : w.IsRangeWord (p + 1) k.val)
    (hγ : (∑ m : Fin n, if p + 1 ≤ m.val ∧ m ≤ k then (w.countIdx m : ℝ) / Λ.getD m.val 0 else 0) = 1) :
    w.length ≤ T := by
  have hT_nn : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg T
  have hlen_eq := ren_word_length_eq_sum_countIdx p k w fun x hx =>
    ⟨(hα.2 x hx).1, Fin.le_def.mpr (hα.2 x hx).2⟩
  have hle_sum : (w.length : ℝ) ≤ (T : ℝ) *
      ∑ m : Fin n, if p + 1 ≤ m.val ∧ m ≤ k then (w.countIdx m : ℝ) / Λ.getD m.val 0 else 0 := by
    rw [hlen_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun m _ => ?_
    split_ifs with hm
    · have hm1 : 1 ≤ m.val := Nat.le_trans (Nat.le_add_left 1 p) hm.1
      have hm_lt : m.val < Λ.length := by
        rw [hΛ_len]
        exact Nat.lt_of_le_of_lt (Fin.le_def.mp hm.2) hkμ
      have hlam_bd := hΛ_mem.2.2.2.1 m.val hm_lt hm1
      have hget : Λ.getD m.val 0 = Λ[m.val]'hm_lt := _root_.List.getD_eq_getElem Λ 0 hm_lt
      rw [hget]
      have hlam_pos : 0 < Λ[m.val]'hm_lt := by linarith [hlam_bd.1]
      have hcnt_nn : (0 : ℝ) ≤ (w.countIdx m : ℝ) := Nat.cast_nonneg _
      rw [← mul_div_assoc, le_div_iff₀ hlam_pos]
      calc (w.countIdx m : ℝ) * Λ[m.val]'hm_lt
          ≤ (w.countIdx m : ℝ) * (T : ℝ) := mul_le_mul_of_nonneg_left hlam_bd.2 hcnt_nn
        _ = (T : ℝ) * (w.countIdx m : ℝ) := mul_comm _ _
    · exact mul_nonneg hT_nn le_rfl
  rw [hγ, mul_one] at hle_sum
  exact Nat.cast_le.mp hle_sum

private theorem renStepXI_XII {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n} (hST : S_pt.T = T)
    {R R' η : ℝ} (hR1 : 1 < R) {w₀ : Cn n} (hw₀_sup : supNorm w₀ ≤ η)
    (hη_le : η ≤ renEtaRen n T K) (hw₀_one : w₀ ∈ closedPolydiscR n 1) (_hw₀_poly : w₀ ∈ polydiscR n R)
    {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    {Θ ΘInv : Cn n → Cn n}
    (hΘ_hol : IsHolPolyMap Θ) (hΘInv_hol : IsHolPolyMap ΘInv)
    (hΘ_L : Function.LeftInverse ΘInv Θ) (hΘ_R : Function.RightInverse ΘInv Θ)
    (hΘ_zero : Θ 0 = w₀)
    (h_maps : Set.MapsTo Θ (polydiscR n R') (polydiscR n R)) (hR'1 : 1 ≤ R') :
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      (renFren n K).B.c_xi ≤
        ‖C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
          (C84.Word.realize (fun j => VField.pullback Θ (sys.L j)) (sys.w k)) 0‖ ∧
      ‖C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
        (C84.Word.realize (fun j => VField.pullback Θ (sys.L j)) (sys.w k)) 0‖ ≤
          (renFren n K).B.C_xi) ∧
    (∀ k : Fin n, p + 1 ≤ k.val → k.val < μ → ∀ z ∈ polydiscR n R',
      (sys.rSys k ∘ Θ) z = C84.realPartChoice (sys.useIm k)
        (C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
          (C84.Word.realize (fun j => VField.pullback Θ (sys.L j)) (sys.w k).tail) z)) := by
  have hΘ_diff : Differentiable ℂ Θ := hΘ_hol.differentiable
  have hΘInv_diff : Differentiable ℂ ΘInv := hΘInv_hol.differentiable
  have hΘ_bi_univ : IsBiholomorphOn Θ Set.univ Set.univ :=
    ⟨isOpen_univ, isOpen_univ, hΘ_diff.differentiableOn, Set.mapsTo_univ _ _,
      ΘInv, hΘInv_diff.differentiableOn, Set.mapsTo_univ _ _,
      fun w _ => hΘ_L w, fun z _ => hΘ_R z⟩
  have hbi := (hΘ_bi_univ.restr_source (isOpen_polydiscR R') (Set.subset_univ _)).2.2
  have hU_img_sub : Θ '' polydiscR n R' ⊆ polydiscR n R := Set.image_subset_iff.mpr h_maps
  have hr1_img : ContDiffOn ℝ ∞ (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) (Θ '' polydiscR n R') :=
    sys.smooth_r1.cplx.mono hU_img_sub
  have hrealize_pb : ∀ u : C84.Word n,
      C84.Word.realize (fun j => VField.pullback Θ (sys.L j)) u =
        (C84.Word.realize sys.L u).map (CVField.pullback Θ) := fun u => by
    unfold C84.Word.realize
    rw [_root_.List.map_map]
    refine _root_.List.map_congr_left fun xb _ => ?_
    by_cases hb : xb.2 <;> simp [hb, Function.comp_apply, CVField.pullback_ofHol, CVField.pullback_ofBar]
  have hpure_word : ∀ {k : Fin n} (hkμ : k.val < μ) {u : C84.Word n},
      2 ≤ u.length → (∀ x ∈ u, p + 1 ≤ x.1.val ∧ x.1.val ≤ k.val) →
      C84.IsPureFieldList (Θ '' polydiscR n R') (C84.Word.realize sys.L u) := by
    intro k hkμ u hu2 hu_rng
    refine ⟨by simpa [C84.Word.realize] using hu2, fun X hX => ?_⟩
    rw [C84.Word.realize, _root_.List.mem_map] at hX
    rcases hX with ⟨xb, hxb, rfl⟩
    have hxb1 : 1 ≤ xb.1.val := Nat.le_trans (Nat.le_add_left 1 p) (hu_rng xb hxb).1
    have hxbμ : xb.1.val < μ := Nat.lt_of_le_of_lt (hu_rng xb hxb).2 hkμ
    have hLk_sm := (sys.smooth_Lk xb.1 hxb1 hxbμ).mono hU_img_sub
    cases xb.2
    · exact ⟨⟨hLk_sm, contDiffOn_const⟩, CVField.isPure_ofHol _⟩
    · exact ⟨⟨contDiffOn_const, hLk_sm⟩, CVField.isPure_ofBar _⟩
  refine ⟨fun k hkp hkμ => ?_, fun k hkp hkμ z hz => ?_⟩
  · have hlen3 := sys.cl_xi_len k hkp hkμ
    have hα := sys.cl_xi_alpha k hkp hkμ
    have hpure := hpure_word hkμ (by omega) hα.2
    have h0R' : (0 : Cn n) ∈ polydiscR n R' := zero_mem_polydiscR (lt_of_lt_of_le zero_lt_one hR'1)
    have hnat := (Catlin.C87.W7b.naturality (n := n)).1 hbi hr1_img hpure 0 h0R'
    rw [← hrealize_pb (sys.w k)] at hnat
    change C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
        (C84.Word.realize (fun j => VField.pullback Θ (sys.L j)) (sys.w k)) 0 =
      C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) (C84.Word.realize sys.L (sys.w k)) (Θ 0) at hnat
    rw [hnat, hΘ_zero]
    let Ls := C84.Word.realize sys.L (sys.w k)
    let g := C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) Ls
    have hLs_mem : ∀ X ∈ Ls, ∃ j : Fin n, 1 ≤ j.val ∧ j.val < μ ∧
        (X = CVField.ofHol (sys.L j) ∨ X = CVField.ofBar (sys.L j)) := by
      intro X hX
      dsimp only [Ls] at hX
      rw [C84.Word.realize, _root_.List.mem_map] at hX
      rcases hX with ⟨xb, hxb, rfl⟩
      have hxb1 : 1 ≤ xb.1.val := Nat.le_trans (Nat.le_add_left 1 p) (hα.2 xb hxb).1
      have hxbμ : xb.1.val < μ := Nat.lt_of_le_of_lt (hα.2 xb hxb).2 hkμ
      cases xb.2
      · exact ⟨xb.1, hxb1, hxbμ, Or.inl rfl⟩
      · exact ⟨xb.1, hxb1, hxbμ, Or.inr rfl⟩
    have hLs_sm : ∀ X ∈ Ls, X.SmoothOn (polydiscR n R) := fun X hX => by
      obtain ⟨j, hj1, hjμ, rfl | rfl⟩ := hLs_mem X hX
      · exact ⟨sys.smooth_Lk j hj1 hjμ, contDiffOn_const⟩
      · exact ⟨contDiffOn_const, sys.smooth_Lk j hj1 hjμ⟩
    have hg_cd : ContDiffOn ℝ ∞ g (polydiscR n R) :=
      ren_evalListDdbar_contDiffOn (isOpen_polydiscR R) sys.smooth_r1.cplx hLs_sm
    have hw_len_T : (sys.w k).length ≤ T :=
      ren_word_length_le_T (hST ▸ sys.cl_i_mem) sys.cl_i_len hkμ hα (sys.cl_xi_gamma k hkp hkμ).2
    have hLs_len : Ls.length = (sys.w k).length := by simp [Ls, C84.Word.realize]
    let M_xi : ℝ := ∑ l ∈ Finset.range (T + 1), renEvalListBound n K l 1
    have hM_xi_nn : 0 ≤ M_xi := Finset.sum_nonneg fun l _ => renEvalListBound_nonneg n K l 1
    have hle_M_xi : renEvalListBound n K Ls.length 1 ≤ M_xi := by
      rw [hLs_len]
      exact Finset.single_le_sum (fun l _ => renEvalListBound_nonneg n K l 1)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hw_len_T))
    have hsub1 : closedPolydiscR n 1 ⊆ polydiscR n R :=
      fun w hw => closedPolydiscR_subset_polydiscR_of_lt hR1 hw
    have hdz_bd : ∀ j : Fin n, ∀ z ∈ closedPolydiscR n 1, ‖dz j g z‖ ≤ M_xi := fun j z hz => by
      have hzR : z ∈ polydiscR n R := hsub1 hz
      have h1 := dz_wirt_on j 0 0 hg_cd (isOpen_polydiscR R) (by simp) hzR
      have h1' : dz j g z = wirt (Pi.single j 1) 0 g z := by simpa using h1
      rw [h1']
      exact (ren_evalListDdbar_wirt_le hR1 sys Ls.length Ls (by simp [Ls, C84.Word.realize]; omega)
        rfl hLs_mem 1 (Pi.single j 1) 0 (by simp [midxAbs]) z hz).trans hle_M_xi
    have hdzbar_bd : ∀ j : Fin n, ∀ z ∈ closedPolydiscR n 1, ‖dzbar j g z‖ ≤ M_xi := fun j z hz => by
      have hzR : z ∈ polydiscR n R := hsub1 hz
      have h1 := dzbar_wirt_on j 0 0 hg_cd (isOpen_polydiscR R) (by simp) hzR
      have h1' : dzbar j g z = wirt 0 (Pi.single j 1) g z := by simpa using h1
      rw [h1']
      exact (ren_evalListDdbar_wirt_le hR1 sys Ls.length Ls (by simp [Ls, C84.Word.realize]; omega)
        rfl hLs_mem 1 0 (Pi.single j 1) (by simp [midxAbs]) z hz).trans hle_M_xi
    have hmv := norm_sub_zero_of_wirt_le_on_closedPolydisc (isOpen_polydiscR R) hsub1 hg_cd
      hM_xi_nn hdz_bd hdzbar_bd hw₀_one
    have hslope : 2 * (n : ℝ) * M_xi ≤ renGradXi n T K := by
      change 2 * (n : ℝ) * M_xi ≤ 2 * (n : ℝ) * M_xi + 1
      linarith
    have hdiff_xi : ‖g w₀ - g 0‖ ≤ K.B.c_xi / 2 := by
      have hgx_pos := lt_of_lt_of_le zero_lt_one (one_le_renGradXi n T K)
      have hη_xi : η ≤ K.B.c_xi / (2 * renGradXi n T K) :=
        hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))))
      calc ‖g w₀ - g 0‖ ≤ 2 * (n : ℝ) * M_xi * supNorm w₀ := hmv
        _ ≤ renGradXi n T K * η :=
            mul_le_mul hslope hw₀_sup (Catlin.Cited.cnSupNorm_nonneg w₀) hgx_pos.le
        _ ≤ renGradXi n T K * (K.B.c_xi / (2 * renGradXi n T K)) := by gcongr
        _ = K.B.c_xi / 2 := by field_simp [hgx_pos.ne']
    have hδ := sys.cl_xi_delta k hkp hkμ
    have htri1 : ‖g 0‖ ≤ ‖g w₀‖ + ‖g w₀ - g 0‖ := by
      have := norm_add_le (g w₀) (g 0 - g w₀)
      rw [add_sub_cancel, norm_sub_rev] at this; exact this
    have htri2 : ‖g w₀‖ ≤ ‖g 0‖ + ‖g w₀ - g 0‖ := by
      have := norm_add_le (g 0) (g w₀ - g 0)
      rw [add_sub_cancel] at this; exact this
    change K.B.c_xi / 2 ≤ ‖g w₀‖ ∧ ‖g w₀‖ ≤ 2 * K.B.C_xi
    have hc11_le : K.B.c_xi / 2 ≤ K.B.C_xi := by linarith [K.B.c_xi_le_one, K.B.one_le_C_xi]
    refine ⟨by linarith [hδ.1], by linarith [hδ.2]⟩
  · have hlen3 := sys.cl_xi_len k hkp hkμ
    have hα := sys.cl_xi_alpha k hkp hkμ
    have htail_len : 2 ≤ (sys.w k).tail.length := by simp; omega
    have htail_rng : ∀ x ∈ (sys.w k).tail, p + 1 ≤ x.1.val ∧ x.1.val ≤ k.val := fun x hx =>
      hα.2 x (_root_.List.mem_of_mem_tail hx)
    have hpure := hpure_word hkμ htail_len htail_rng
    have hnat := (Catlin.C87.W7b.naturality (n := n)).1 hbi hr1_img hpure z hz
    rw [← hrealize_pb (sys.w k).tail] at hnat
    change C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
        (C84.Word.realize (fun j => VField.pullback Θ (sys.L j)) (sys.w k).tail) z =
      C84.evalListDdbar (cplx (sys.rSys ⟨0, S_pt.n_pos⟩)) (C84.Word.realize sys.L (sys.w k).tail) (Θ z) at hnat
    dsimp only [Function.comp_apply]
    rw [hnat]
    exact sys.cl_xii k hkp hkμ (Θ z) (h_maps hz)

private theorem renStep8 {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n}
    {R R' : ℝ} {p μ : ℕ} (sys : Tracked R S_pt K p μ)
    (Θ : Cn n → Cn n) (hP1_Θ : SatisfiesP1 T (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
    {w₀ : Cn n} {hz'U : sys.ψ w₀ ∈ S_pt.U₀} {hz'f : sys.ψ w₀ ∈ frontier S_pt.Ω}
    (pre : PreTrackedNoIvX R'
      { S_pt with z₀' := sys.ψ w₀, z₀'_mem_U₀ := hz'U, z₀'_mem_frontier := hz'f }
      (renFren n K) p μ)
    (hpre_rSys : pre.rSys = fun i => sys.rSys i ∘ Θ)
    (hpre_Λ : pre.Λ = sys.Λ) :
    (μ = 1 → pre.SatisfiesX) ∧
    (∀ {S₀ : standing n} (st6 : ConstantOrderUpToStage6 S₀) {δ_tail : ℝ},
      st6.IsTailDiscAt δ_tail →
      ∀ {hδ₀_pos : 0 < S_pt.δ₀} {hδ₀_lt : S_pt.δ₀ < 1}
        {hz₀U : S_pt.z₀' ∈ S₀.U₀} {hz₀f : S_pt.z₀' ∈ frontier S₀.Ω},
        S_pt = S₀.toStandingData hδ₀_pos hδ₀_lt S_pt.z₀' hz₀U hz₀f →
        (renFren n K).Dominates st6.KStarAll →
        sys.ψ w₀ ∈ st6.V →
        S_pt.δ₀ ≤ δ_tail →
        pre.SatisfiesIv) := by
  refine ⟨fun hμ1 α β hwt => ?_, fun {S₀} st6 δ_tail htail hδ₀_pos hδ₀_lt hz₀U hz₀f hS hdom hzV hδt => ?_⟩
  · have hΛ_len : sys.Λ.length = 1 := by rw [sys.cl_i_len, hμ1]
    have hΛ_eq : sys.Λ = [1] := by
      rcases hmatch : sys.Λ with _ | ⟨x, tl⟩
      · simp [hmatch] at hΛ_len
      · have htl : tl = [] := by
          simp only [hmatch, _root_.List.length_cons] at hΛ_len
          exact _root_.List.length_eq_zero_iff.mp (by omega)
        subst htl
        have h0 : (sys.Λ)[0]'(by omega) = 1 := sys.cl_i_mem.2.2.1 (by omega)
        simp only [hmatch, _root_.List.getElem_cons_zero] at h0
        rw [h0]
    have hwt_abs : listWt pre.Λ (α + β) = ((midxAbs α + midxAbs β : ℕ) : ℝ) := by
      rw [hpre_Λ, hΛ_eq, listWt_eq_sum_div_tildeLambdaVec (by simp)]
      have hvec : ∀ j : Fin n, tildeLambdaVec n ([1] : _root_.List ℝ) j = 1 := fun j => by
        by_cases hj : j.val < 1
        · have hj0 : j.val = 0 := by omega
          rw [tildeLambdaVec_of_lt _ (by simp; omega)]
          simp [hj0]
        · rw [tildeLambdaVec_of_ge (by simp) (by simp; omega)]
          simp
      simp_rw [hvec, div_one]
      push_cast
      unfold midxAbs
      simp [Finset.sum_add_distrib]
    rw [hwt_abs] at hwt
    have hsum0 : midxAbs α + midxAbs β = 0 := by
      have : ((midxAbs α + midxAbs β : ℕ) : ℝ) < ((1 : ℕ) : ℝ) := by simpa using hwt
      exact Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp (Nat.cast_lt.mp this))
    have hα0 : α = 0 := midxAbs_eq_zero_iff (by omega)
    have hβ0 : β = 0 := midxAbs_eq_zero_iff (by omega)
    subst hα0 hβ0
    have hr0 : pre.rSys ⟨0, S_pt.n_pos⟩ 0 = 0 := by
      rw [hpre_rSys]
      exact hP1_Θ.1
    simpa [cplx_apply, hr0] using
      mul_nonneg (zero_le_one.trans (renFren n K).B.one_le_C_x)
        (Real.rpow_nonneg (StandingData.delta_pos _ _).le _)
  · have hq : S_pt.q = S₀.q := congrArg StandingData.q hS
    have hT₀ : S_pt.T₀ = S₀.T₀ := congrArg StandingData.T₀ hS
    have hT : S_pt.T = S₀.T := congrArg StandingData.T hS
    have hΩ : S_pt.Ω = S₀.Ω := congrArg StandingData.Ω hS
    have hU₀ : S_pt.U₀ = S₀.U₀ := congrArg StandingData.U₀ hS
    have hr : S_pt.r = S₀.r := congrArg StandingData.r hS
    let hz'f_S0 : sys.ψ w₀ ∈ frontier S₀.Ω := hΩ ▸ hz'f
    have hS_eq :
        ({ S_pt with z₀' := sys.ψ w₀, z₀'_mem_U₀ := hz'U, z₀'_mem_frontier := hz'f } : StandingData n) =
          st6.standingDataAt hδ₀_pos hδ₀_lt (sys.ψ w₀) hzV hz'f_S0 := by
      cases S_pt with
      | mk q T₀ T params δ₀ δ₀_pos δ₀_lt_one Ω U₀ r isDef lpsc z₀' mzU mzf =>
        dsimp only at hq hT₀ hT hΩ hU₀ hr
        subst hq hT₀ hT hΩ hU₀ hr
        rfl
    have hδ₀' : (S_pt.δ₀) ≤ δ_tail := hδt
    have hiv_aux : ∀ {S₁ S₂ : StandingData n} (hEq : S₁ = S₂)
        (pre1 : PreTrackedNoIvX R' S₁ (renFren n K) p μ),
        (∀ pre2 : PreTrackedNoIvX R' S₂ (renFren n K) p μ, pre2.SatisfiesIv) →
        pre1.SatisfiesIv := by
      intro S₁ S₂ hEq pre1 h2
      subst hEq
      exact h2 pre1
    exact hiv_aux hS_eq pre fun pre2 => htail hδ₀_pos hδ₀_lt hδ₀' hzV hz'f_S0 pre2 hdom

private theorem renThetaProps_aux {n T μ : ℕ} (K : ConstPackage)
    {w₀ : Cn n} {η : ℝ} (hw₀_nn : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hw₀_le : supNorm w₀ ≤ η) (_hη_le : η ≤ renEtaRen n T K)
    (Θ₁ Θ₁Inv : Cn n → Cn n)
    (hΘ1_hol : IsHolPolyMap Θ₁)
    (hΘ1Inv_hol : IsHolPolyMap Θ₁Inv)
    (hΘ1_L : Function.LeftInverse Θ₁Inv Θ₁)
    (hΘ1_R : Function.RightInverse Θ₁Inv Θ₁)
    (hΘ1_UT : IsUpperTriangularMap Θ₁)
    (hΘ1_tail : IsTailTranslationFrom μ Θ₁)
    (hΘ1_zero : Θ₁ 0 = 0)
    (step10 : CTnorm T (closedPolydiscR n 4) (Θ₁ - _root_.id) ≤
      (n : ℝ) * renCcomp n T * renCN n T K * η)
    (hΘ1Inv_5 : CTnorm T (closedPolydiscR n 5) (Θ₁Inv - _root_.id) ≤
      (n : ℝ) * renCcomp n T * renCN n T K * η) :
    IsHolPolyMap ((fun u => u + w₀) ∘ Θ₁) ∧
    IsHolPolyMap (Θ₁Inv ∘ (fun z => z - w₀)) ∧
    Function.LeftInverse (Θ₁Inv ∘ (fun z => z - w₀)) ((fun u => u + w₀) ∘ Θ₁) ∧
    Function.RightInverse (Θ₁Inv ∘ (fun z => z - w₀)) ((fun u => u + w₀) ∘ Θ₁) ∧
    IsUpperTriangularMap ((fun u => u + w₀) ∘ Θ₁) ∧
    IsTailTranslationFrom μ ((fun u => u + w₀) ∘ Θ₁) ∧
    ((fun u => u + w₀) ∘ Θ₁) 0 = w₀ ∧
    CTnorm T (closedPolydiscR n 4) ((fun u => u + w₀) ∘ Θ₁ - _root_.id) ≤ renCren n T K * η ∧
    CTnorm T (closedPolydiscR n 4) (Θ₁Inv ∘ (fun z => z - w₀) - _root_.id) ≤ renCren n T K * η := by
  have hΘ1_diff : Differentiable ℂ Θ₁ := hΘ1_hol.differentiable
  have hΘ1Inv_diff : Differentiable ℂ Θ₁Inv := hΘ1Inv_hol.differentiable
  refine ⟨(IsHolPolyMap.id.add_const w₀).comp hΘ1_hol,
    hΘ1Inv_hol.comp (IsHolPolyMap.id.sub_const w₀),
    fun x => by dsimp only [Function.comp_apply]; rw [add_sub_cancel_right]; exact hΘ1_L x,
    fun y => by dsimp only [Function.comp_apply]; rw [hΘ1_R (y - w₀), sub_add_cancel],
    (IsUpperTriangularMap.add_const w₀).comp hΘ1_UT,
    (IsTailTranslationFrom.add_const μ w₀).comp hΘ1_tail,
    by dsimp only [Function.comp_apply]; rw [hΘ1_zero, zero_add], ?_, ?_⟩
  · have hadd := ctnorm_add_const_le (T := T) (ρ := 4) hΘ1_diff hw₀_nn hw₀_le
    calc CTnorm T (closedPolydiscR n 4) ((fun u => u + w₀) ∘ Θ₁ - _root_.id)
        ≤ CTnorm T (closedPolydiscR n 4) (Θ₁ - _root_.id) + η := hadd
      _ ≤ (n : ℝ) * renCcomp n T * renCN n T K * η + η := add_le_add step10 le_rfl
      _ = renCren n T K * η := by unfold renCren; ring
  · have hc_nn : 0 ≤ (n : ℝ) * renCcomp n T * renCN n T K := by
      have hc := zero_le_one.trans (one_le_renCcomp n T)
      have hcn := zero_le_one.trans (one_le_renCN n T K)
      positivity
    have hsub := ctnorm_comp_sub_const_le hΘ1Inv_diff hw₀_nn hη_half hw₀_le hc_nn hΘ1Inv_5
    calc CTnorm T (closedPolydiscR n 4) (Θ₁Inv ∘ (fun z => z - w₀) - _root_.id)
        ≤ ((n : ℝ) * renCcomp n T * renCN n T K + 1) * η := hsub
      _ = renCren n T K * η := by unfold renCren; ring

private theorem renThetaProps {n T μ : ℕ} (hμn : μ ≤ n) (K : ConstPackage)
    {w₀ : Cn n} {η : ℝ} (hw₀_nn : 0 ≤ η) (hη_half : η ≤ 1 / 2)
    (hw₀_le : supNorm w₀ ≤ η)
    (N_step NInv_step : Fin μ → Cn n → Cn n)
    (hN_all : ∀ j : Fin μ,
      AdmissibleMap ⟨j.val, Nat.lt_of_lt_of_le j.isLt hμn⟩ (N_step j) ∧
      AdmissibleMap ⟨j.val, Nat.lt_of_lt_of_le j.isLt hμn⟩ (NInv_step j) ∧
      Function.LeftInverse (NInv_step j) (N_step j) ∧
      Function.RightInverse (NInv_step j) (N_step j) ∧
      (∀ (i : Fin n) (z : Cn n), i.val ≠ j.val → N_step j z i = z i) ∧
      (∀ (i : Fin n) (z : Cn n), i.val ≠ j.val → NInv_step j z i = z i) ∧
      CTnorm T (closedPolydiscR n 8) (N_step j - _root_.id) ≤ renCN n T K * η ∧
      CTnorm T (closedPolydiscR n 8) (NInv_step j - _root_.id) ≤ renCN n T K * η)
    (hη_le : η ≤ renEtaRen n T K) :
    let Θ := (fun u => u + w₀) ∘ ((_root_.List.ofFn N_step).foldr Function.comp _root_.id)
    let ΘInv := ((_root_.List.ofFn NInv_step).reverse.foldr Function.comp _root_.id) ∘ (fun z => z - w₀)
    IsHolPolyMap Θ ∧
    IsHolPolyMap ΘInv ∧
    Function.LeftInverse ΘInv Θ ∧
    Function.RightInverse ΘInv Θ ∧
    IsUpperTriangularMap Θ ∧
    IsTailTranslationFrom μ Θ ∧
    Θ 0 = w₀ ∧
    CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ renCren n T K * η ∧
    CTnorm T (closedPolydiscR n 4) (ΘInv - _root_.id) ≤ renCren n T K * η := by
  let Θ₁ : Cn n → Cn n := (_root_.List.ofFn N_step).foldr Function.comp _root_.id
  let Θ₁Inv : Cn n → Cn n := (_root_.List.ofFn NInv_step).reverse.foldr Function.comp _root_.id
  have hΘ1_hol : IsHolPolyMap Θ₁ := list_foldr_comp_holPoly _ fun G hG => by
    rw [_root_.List.mem_ofFn] at hG
    rcases hG with ⟨j, rfl⟩
    exact (hN_all j).1.isPolyAutomorphism.1
  have hΘ1Inv_hol : IsHolPolyMap Θ₁Inv := list_foldr_comp_holPoly _ fun G hG => by
    rw [_root_.List.mem_reverse, _root_.List.mem_ofFn] at hG
    rcases hG with ⟨j, rfl⟩
    exact (hN_all j).2.1.isPolyAutomorphism.1
  have hΘ1_L : Function.LeftInverse Θ₁Inv Θ₁ := by
    refine list_foldr_comp_leftInv (_root_.List.ofFn N_step) (_root_.List.ofFn NInv_step) (by simp) ?_
    intro i hi1 _
    simp only [_root_.List.getElem_ofFn]
    exact (hN_all ⟨i, by simpa using hi1⟩).2.2.1
  have hΘ1_R : Function.RightInverse Θ₁Inv Θ₁ := by
    refine list_foldr_comp_rightInv (_root_.List.ofFn N_step) (_root_.List.ofFn NInv_step) (by simp) ?_
    intro i hi1 _
    simp only [_root_.List.getElem_ofFn]
    exact (hN_all ⟨i, by simpa using hi1⟩).2.2.2.1
  have hΘ1_UT : IsUpperTriangularMap Θ₁ := list_foldr_comp_upperTriangular _ fun G hG => by
    rw [_root_.List.mem_ofFn] at hG
    rcases hG with ⟨j, rfl⟩
    exact admissible_isUpperTriangular (hN_all j).1 fun i z hi =>
      (hN_all j).2.2.2.2.1 i z (fun hval => hi (Fin.ext hval))
  have hΘ1_tail : IsTailTranslationFrom μ Θ₁ := list_foldr_comp_tailTranslation _ fun G hG => by
    rw [_root_.List.mem_ofFn] at hG
    rcases hG with ⟨j, rfl⟩
    exact isTailTranslation_of_fix_ne (hN_all j).2.2.2.2.1
  have hΘ1_zero : Θ₁ 0 = 0 := list_foldr_comp_zero _ fun G hG => by
    rw [_root_.List.mem_ofFn] at hG
    rcases hG with ⟨j, rfl⟩
    exact (hN_all j).1.map_zero
  have hn_comp_CN_le : (n : ℝ) * renCcomp n T * renCN n T K * η ≤ 1 := by
    have hcr_pos : 0 < renCren n T K := lt_of_lt_of_le zero_lt_one (one_le_renCren n T K)
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hη_bd : η ≤ 1 / (2 * ((n : ℝ) + 1) * renCren n T K) :=
      hη_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))
    have hmul : renCren n T K * η ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      calc renCren n T K * η
          ≤ renCren n T K * (1 / (2 * ((n : ℝ) + 1) * renCren n T K)) := by gcongr
        _ = 1 / (2 * ((n : ℝ) + 1)) := by field_simp [hcr_pos.ne', hn1_pos.ne']
    have h1_le : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hhalf : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hcr : (n : ℝ) * renCcomp n T * renCN n T K ≤ renCren n T K := by
      unfold renCren; linarith
    have h1 : (n : ℝ) * renCcomp n T * renCN n T K * η ≤ renCren n T K * η :=
      mul_le_mul_of_nonneg_right hcr hw₀_nn
    linarith
  have step9 := renStep9 hμn K hw₀_nn
    (fun j => (hN_all j).1.isPolyAutomorphism.1)
    (fun j => (hN_all j).2.2.2.2.2.2.1)
    hn_comp_CN_le
  have step10 : CTnorm T (closedPolydiscR n 4) (Θ₁ - _root_.id) ≤
      (n : ℝ) * renCcomp n T * renCN n T K * η := by
    have h0 := step9 0 (Nat.zero_le μ)
    rw [_root_.List.drop_zero, Nat.sub_zero] at h0
    have hμn_real : (μ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hμn
    have hc := zero_le_one.trans (one_le_renCcomp n T)
    have hcn := zero_le_one.trans (one_le_renCN n T K)
    exact h0.trans (by gcongr)
  have hΘ1Inv_5 := renStep12_inv hμn K hw₀_nn
    (fun j => (hN_all j).2.1.isPolyAutomorphism.1)
    (fun j => (hN_all j).2.2.2.2.2.2.2)
    hn_comp_CN_le
  exact renThetaProps_aux K hw₀_nn hη_half hw₀_le hη_le Θ₁ Θ₁Inv
    hΘ1_hol hΘ1Inv_hol hΘ1_L hΘ1_R hΘ1_UT hΘ1_tail hΘ1_zero step10 hΘ1Inv_5

private noncomputable def renBuildPre {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n} (hST : S_pt.T = T)
    {R R' η : ℝ} (hR1 : 1 < R) (hR'1 : 1 ≤ R') (hR'R : R' ≤ R - renCren n T K * η)
    {p μ : ℕ} (sys : Tracked R S_pt K p μ) {w₀ : Cn n}
    (hw₀_sup : supNorm w₀ ≤ η) (hw₀_nn : 0 ≤ η) (hη_le : η ≤ renEtaRen n T K)
    (hw₀_one : w₀ ∈ closedPolydiscR n 1) (hw₀_poly : w₀ ∈ polydiscR n R)
    (hz'U : sys.ψ w₀ ∈ S_pt.U₀) (hz'f : sys.ψ w₀ ∈ frontier S_pt.Ω)
    (Θ ΘInv : Cn n → Cn n)
    (hΘ_hol : IsHolPolyMap Θ) (hΘInv_hol : IsHolPolyMap ΘInv)
    (hΘ_L : Function.LeftInverse ΘInv Θ) (hΘ_R : Function.RightInverse ΘInv Θ)
    (hΘ_UT : IsUpperTriangularMap Θ) (hΘ_zero : Θ 0 = w₀)
    (hΘ_ct : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ renCren n T K * η)
    (hΘInv_ct : CTnorm T (closedPolydiscR n 4) (ΘInv - _root_.id) ≤ renCren n T K * η)
    (hP1_Θ : SatisfiesP1 T (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
    (hP2_Θ : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
      SatisfiesP2At T j (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
    (hPJ_Θ : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      dz k (cplx (sys.rSys k ∘ Θ)) 0 = 1 ∧ SatisfiesPJ T k (sys.rSys k ∘ Θ)) :
    PreTrackedNoIvX R'
      { S_pt with z₀' := sys.ψ w₀, z₀'_mem_U₀ := hz'U, z₀'_mem_frontier := hz'f }
      (renFren n K) p μ :=
  have hΘ_diff : Differentiable ℂ Θ := hΘ_hol.differentiable
  have hΘInv_diff : Differentiable ℂ ΘInv := hΘInv_hol.differentiable
  have step4 := renStep4 K sys.hR.2 hw₀_nn hR'R hΘ_diff hΘ_ct
  have step5 := renStep5 K (hST ▸ S_pt.three_le_T) sys.hR.2 hR'1 hR'R hw₀_nn hη_le sys
    hΘ_diff hΘ_UT hΘ_ct step4.1
  have step6 := renStep6 K (hST ▸ S_pt.three_le_T) hR1 sys.hR.2 hR'1 hR'R hw₀_nn hη_le sys
    hΘ_hol hΘInv_hol hΘ_L hΘ_R hΘ_ct hΘInv_ct step4.1
  have step7 := renStep7 K hR1 hw₀_sup hη_le hw₀_one hw₀_poly sys
    hΘ_hol hΘInv_hol hΘ_L hΘ_R hΘ_zero step4.2
  have stepV := renStepV K hST hR1 sys.hR.2 hR'1 hR'R hw₀_nn hη_le sys
    hΘ_hol hΘ_ct step4.1 hP1_Θ hP2_Θ
  have stepVI := renStepVI K hST hR1 sys.hR.2 hR'1 hR'R hw₀_nn hη_le sys
    hΘ_hol hΘ_ct step4.1 hPJ_Θ
  have stepIX := renStepIX sys hΘ_hol hΘInv_hol hΘ_L hΘ_R step4.1
  have stepXI_XII := renStepXI_XII K hST hR1 hw₀_sup hη_le hw₀_one hw₀_poly sys
    hΘ_hol hΘInv_hol hΘ_L hΘ_R hΘ_zero step4.1 hR'1
  have hΘ_bi_univ : IsBiholomorphOn Θ Set.univ Set.univ :=
    ⟨isOpen_univ, isOpen_univ, hΘ_diff.differentiableOn, Set.mapsTo_univ _ _,
      ΘInv, hΘInv_diff.differentiableOn, Set.mapsTo_univ _ _,
      fun w _ => hΘ_L w, fun z _ => hΘ_R z⟩
  have hbi := (hΘ_bi_univ.restr_source (isOpen_polydiscR R') (Set.subset_univ _)).2.2
  have hΘ_cdOn : ContDiffOn ℝ ∞ Θ (polydiscR n R') :=
    hΘ_diff.differentiableOn.contDiffOn_real (isOpen_polydiscR R') le_rfl
  { rSys := fun i => sys.rSys i ∘ Θ
    L := fun j => VField.pullback Θ (sys.L j)
    hR := ⟨hR'1, by
      have hcr_nn : 0 ≤ renCren n T K * η :=
        mul_nonneg (zero_le_one.trans (one_le_renCren n T K)) hw₀_nn
      linarith [sys.hR.2]⟩
    hpv := sys.hpv
    hvn := sys.hvn
    smooth_r1 := sys.smooth_r1.comp hΘ_cdOn step4.1
    smooth_rk := fun k hkp hkμ => (sys.smooth_rk k hkp hkμ).comp hΘ_cdOn step4.1
    smooth_Lk := fun k hk1 hkμ =>
      VField.pullback_contDiffOn hbi ((sys.smooth_Lk k hk1 hkμ).mono (Set.image_subset_iff.mpr step4.1))
    Λ := sys.Λ
    cl_i_len := sys.cl_i_len
    cl_i_mem := sys.cl_i_mem
    cl_i_two := sys.cl_i_two
    ψ := sys.ψ ∘ Θ
    ψInv := ΘInv ∘ sys.ψInv
    κ := sys.κ
    cl_ii_hol_ψ := sys.cl_ii_hol_ψ.comp hΘ_diff
    cl_ii_hol_ψInv := hΘInv_diff.comp sys.cl_ii_hol_ψInv
    cl_ii_leftInv := fun x => by
      dsimp only [Function.comp_apply]
      rw [sys.cl_ii_leftInv (Θ x), hΘ_L x]
    cl_ii_rightInv := fun y => by
      dsimp only [Function.comp_apply]
      rw [hΘ_R (sys.ψInv y), sys.cl_ii_rightInv y]
    cl_ii_origin := by simp [Function.comp_apply, hΘ_zero]
    cl_ii_mapsTo := sys.cl_ii_mapsTo.comp step4.1
    cl_ii_κ_pos := sys.cl_ii_κ_pos
    cl_ii_r1 := fun z hz => sys.cl_ii_r1 (Θ z) (step4.1 hz)
    M := sys.M
    cl_iii_a := sys.cl_iii_a
    cl_iii_b := sys.cl_iii_b
    cl_iii_c := sys.cl_iii_c
    cl_iii_d := step5.1
    cl_iii_e := step5.2
    R₁ := fun z => (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ) z -
      (2 * (z ⟨0, S_pt.n_pos⟩).re +
        ∑ k : Fin n, if 1 ≤ k.val ∧ k.val ≤ p then ‖z k‖ ^ 2 else 0)
    cl_v_smooth := stepV.1
    cl_v_zero := stepV.2.1
    cl_v_dzero := stepV.2.2.1
    cl_v_eq := stepV.2.2.2.1
    cl_v_a := stepV.2.2.2.2.1
    cl_v_b := stepV.2.2.2.2.2.1
    cl_v_c := stepV.2.2.2.2.2.2.1
    cl_v_d := stepV.2.2.2.2.2.2.2
    Rk := fun k z => (sys.rSys k ∘ Θ) z - 2 * (z k).re
    cl_vi_smooth := stepVI.1
    cl_vi_eq := stepVI.2.1
    cl_vi_a := stepVI.2.2.1
    cl_vi_b := stepVI.2.2.2.1
    cl_vi_c := stepVI.2.2.2.2
    cl_vii := step6.1
    cl_viii_levi := step6.2.1
    cl_viii_det := step6.2.2
    cl_ix_tang := stepIX.1
    cl_ix_orth := stepIX.2
    w := sys.w
    useIm := sys.useIm
    cl_xi_len := sys.cl_xi_len
    cl_xi_alpha := sys.cl_xi_alpha
    cl_xi_beta := sys.cl_xi_beta
    cl_xi_gamma := sys.cl_xi_gamma
    cl_xi_delta := stepXI_XII.1
    cl_xii := stepXI_XII.2
    mapsTo_closed := step7.1
    record_ge := by
      have hrec := sys.record_ge
      have hcp : (renFren n K).c_Pi ≤ K.c_Pi := by
        change K.c_Pi / 2 ≤ K.c_Pi
        linarith [K.c_Pi_pos]
      have hrp : 0 ≤ Real.rpow (S_pt.delta (seqPlus S_pt.T sys.Λ))
          (((μ - 1 : ℕ) : ℝ) * ((S_pt.T : ℝ) ^ (n + 1))⁻¹) :=
        Real.rpow_nonneg (StandingData.delta_pos _ _).le _
      exact (mul_le_mul_of_nonneg_right hcp hrp).trans hrec
    pivots_ge := step7.2 }

private theorem renConstructPre {n T : ℕ} (K : ConstPackage) {S_pt : StandingData n} (hST : S_pt.T = T)
    {R R' η : ℝ} (hR1 : 1 < R) (hR'1 : 1 ≤ R') (hR'R : R' ≤ R - renCren n T K * η)
    {p μ : ℕ} (sys : Tracked R S_pt K p μ) {w₀ : Cn n}
    (hw₀_sup : supNorm w₀ ≤ η) (hw₀_nn : 0 ≤ η) (hη_le : η ≤ renEtaRen n T K)
    (hw₀_one : w₀ ∈ closedPolydiscR n 1) (hw₀_poly : w₀ ∈ polydiscR n R)
    (hz'U : sys.ψ w₀ ∈ S_pt.U₀) (hz'f : sys.ψ w₀ ∈ frontier S_pt.Ω)
    (Θ ΘInv : Cn n → Cn n)
    (hΘ_hol : IsHolPolyMap Θ) (hΘInv_hol : IsHolPolyMap ΘInv)
    (hΘ_L : Function.LeftInverse ΘInv Θ) (hΘ_R : Function.RightInverse ΘInv Θ)
    (hΘ_UT : IsUpperTriangularMap Θ) (hΘ_zero : Θ 0 = w₀)
    (hΘ_ct : CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ renCren n T K * η)
    (hΘInv_ct : CTnorm T (closedPolydiscR n 4) (ΘInv - _root_.id) ≤ renCren n T K * η)
    (hP1_Θ : SatisfiesP1 T (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
    (hP2_Θ : ∀ j : Fin n, 1 ≤ j.val → j.val ≤ p →
      SatisfiesP2At T j (sys.rSys ⟨0, S_pt.n_pos⟩ ∘ Θ))
    (hPJ_Θ : ∀ k : Fin n, p + 1 ≤ k.val → k.val < μ →
      dz k (cplx (sys.rSys k ∘ Θ)) 0 = 1 ∧ SatisfiesPJ T k (sys.rSys k ∘ Θ)) :
    ∃ pre : PreTrackedNoIvX R'
        { S_pt with z₀' := sys.ψ w₀, z₀'_mem_U₀ := hz'U, z₀'_mem_frontier := hz'f }
        (renFren n K) p μ,
      pre.rSys = (fun i => sys.rSys i ∘ Θ) ∧
      pre.L = (fun j => VField.pullback Θ (sys.L j)) ∧
      pre.ψ = sys.ψ ∘ Θ ∧
      pre.ψInv = ΘInv ∘ sys.ψInv ∧
      pre.M = sys.M ∧
      pre.κ = sys.κ ∧
      pre.Λ = sys.Λ ∧
      (μ = 1 → pre.SatisfiesX) ∧
      (∀ {S₀ : standing n} (st6 : ConstantOrderUpToStage6 S₀) {δ_tail : ℝ},
        st6.IsTailDiscAt δ_tail →
        ∀ {hδ₀_pos : 0 < S_pt.δ₀} {hδ₀_lt : S_pt.δ₀ < 1}
          {hz₀U : S_pt.z₀' ∈ S₀.U₀} {hz₀f : S_pt.z₀' ∈ frontier S₀.Ω},
          S_pt = S₀.toStandingData hδ₀_pos hδ₀_lt S_pt.z₀' hz₀U hz₀f →
          (renFren n K).Dominates st6.KStarAll →
          sys.ψ w₀ ∈ st6.V →
          S_pt.δ₀ ≤ δ_tail →
          pre.SatisfiesIv) := by
  let pre := renBuildPre K hST hR1 hR'1 hR'R sys hw₀_sup hw₀_nn hη_le hw₀_one hw₀_poly
    hz'U hz'f Θ ΘInv hΘ_hol hΘInv_hol hΘ_L hΘ_R hΘ_UT hΘ_zero hΘ_ct hΘInv_ct
    hP1_Θ hP2_Θ hPJ_Θ
  have h8 := renStep8 K sys Θ hP1_Θ pre rfl rfl
  exact ⟨pre, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h8.1, h8.2⟩

/-- [c87:aux:W7b-renormalize] Renormalization of a tracked approximate boundary system `ℬ_μ` on `P_R` (`1 < R ≤ 2`) at a nearby boundary point `z' = ψ_μ(w₀) ∈ bΩ` (`|w₀|_∞ ≤ η ≤ η_{\mathrm{ren}}`) via an upper-triangular polynomial automorphism `Θ = τ_{w₀} ∘ N^{(1)} ∘ ⋯ ∘ N^{(μ)}` without rescaling functions. -/
theorem renormalize (n T : ℕ) :
    ∃ (F_ren : ConstPackage → ConstPackage) (η_ren C_ren : ConstPackage → ℝ),
      (∀ K : ConstPackage, 0 < η_ren K ∧ 1 ≤ C_ren K) ∧
      ∀ (K : ConstPackage) {S_pt : StandingData n},
        S_pt.T = T →
        ∀ {R : ℝ}, 1 < R →
        ∀ {p μ : ℕ} (sys : Tracked R S_pt K p μ) {w₀ : Cn n} {η : ℝ},
          supNorm w₀ ≤ η →
          η ≤ η_ren K →
          ∀ (hz'f : sys.ψ w₀ ∈ frontier S_pt.Ω),
            ∃ (hz'U : sys.ψ w₀ ∈ S_pt.U₀)
              (Θ ΘInv : Cn n → Cn n)
              (N_step : Fin μ → Cn n → Cn n),
              (∀ j : Fin μ,
                AdmissibleMap ⟨j.val, Nat.lt_of_lt_of_le j.isLt sys.hvn⟩ (N_step j) ∧
                ∀ (i : Fin n) (z : Cn n), i.val ≠ j.val → N_step j z i = z i) ∧
              Θ = (fun u => u + w₀) ∘ ((_root_.List.ofFn N_step).foldr Function.comp _root_.id) ∧
              IsHolPolyMap Θ ∧
              IsHolPolyMap ΘInv ∧
              Function.LeftInverse ΘInv Θ ∧
              Function.RightInverse ΘInv Θ ∧
              IsUpperTriangularMap Θ ∧
              IsTailTranslationFrom μ Θ ∧
              Θ 0 = w₀ ∧
              CTnorm T (closedPolydiscR n 4) (Θ - _root_.id) ≤ C_ren K * η ∧
              CTnorm T (closedPolydiscR n 4) (ΘInv - _root_.id) ≤ C_ren K * η ∧
              (∀ i : Fin n, (sys.rSys i ∘ Θ) 0 = sys.rSys i w₀) ∧
              ∀ {R' : ℝ}, 1 ≤ R' → R' ≤ R - C_ren K * η →
                ∃ pre : PreTrackedNoIvX R'
                    { S_pt with z₀' := sys.ψ w₀, z₀'_mem_U₀ := hz'U, z₀'_mem_frontier := hz'f }
                    (F_ren K) p μ,
                  pre.rSys = (fun i => sys.rSys i ∘ Θ) ∧
                  pre.L = (fun j => VField.pullback Θ (sys.L j)) ∧
                  pre.ψ = sys.ψ ∘ Θ ∧
                  pre.ψInv = ΘInv ∘ sys.ψInv ∧
                  pre.M = sys.M ∧
                  pre.κ = sys.κ ∧
                  pre.Λ = sys.Λ ∧
                  (μ = 1 → pre.SatisfiesX) ∧
                  (∀ {S₀ : standing n} (st6 : ConstantOrderUpToStage6 S₀) {δ_tail : ℝ},
                    st6.IsTailDiscAt δ_tail →
                    ∀ {hδ₀_pos : 0 < S_pt.δ₀} {hδ₀_lt : S_pt.δ₀ < 1}
                      {hz₀U : S_pt.z₀' ∈ S₀.U₀} {hz₀f : S_pt.z₀' ∈ frontier S₀.Ω},
                      S_pt = S₀.toStandingData hδ₀_pos hδ₀_lt S_pt.z₀' hz₀U hz₀f →
                      (F_ren K).Dominates st6.KStarAll →
                      sys.ψ w₀ ∈ st6.V →
                      S_pt.δ₀ ≤ δ_tail →
                      pre.SatisfiesIv) := by
  refine ⟨renFren n, renEtaRen n T, renCren n T,
    fun K => ⟨renEtaRen_pos n T K, one_le_renCren n T K⟩, ?_⟩
  intro K S_pt hST R hR1 p μ sys w₀ η hw₀_le hη_le hz'f
  have hw₀_nn : 0 ≤ η := (Catlin.Cited.cnSupNorm_nonneg w₀).trans hw₀_le
  have hη_half : η ≤ 1 / 2 := hη_le.trans (min_le_left _ _)
  have hw₀_one : w₀ ∈ closedPolydiscR n 1 := by
    rw [mem_closedPolydiscR_iff_supNorm_le zero_le_one]
    linarith
  have hw₀_poly : w₀ ∈ polydiscR n R :=
    closedPolydiscR_subset_polydiscR_of_lt hR1 hw₀_one
  have hz'U : sys.ψ w₀ ∈ S_pt.U₀ := sys.cl_ii_mapsTo hw₀_poly
  have step1 := renStep1 (T := T) K hR1 sys hw₀_le hw₀_one hw₀_poly
  have step3 := renStep3 K hST hR1 sys hw₀_nn hη_le hw₀_one hw₀_poly hz'U hz'f step1
  rcases step3 with ⟨N_step, NInv_step, hN_all, hP1_Θ, hP2_Θ, hPJ_Θ⟩
  let Θ : Cn n → Cn n := (fun u => u + w₀) ∘ ((_root_.List.ofFn N_step).foldr Function.comp _root_.id)
  let ΘInv : Cn n → Cn n :=
    ((_root_.List.ofFn NInv_step).reverse.foldr Function.comp _root_.id) ∘ (fun z => z - w₀)
  obtain ⟨hΘ_hol, hΘInv_hol, hΘ_L, hΘ_R, hΘ_UT, hΘ_tail, hΘ_zero, hΘ_ct, hΘInv_ct⟩ :=
    renThetaProps sys.hvn K hw₀_nn hη_half hw₀_le N_step NInv_step hN_all hη_le
  refine ⟨hz'U, Θ, ΘInv, N_step, fun j => ⟨(hN_all j).1, (hN_all j).2.2.2.2.1⟩, rfl,
    hΘ_hol, hΘInv_hol, hΘ_L, hΘ_R, hΘ_UT, hΘ_tail, hΘ_zero, hΘ_ct, hΘInv_ct,
    fun i => by change sys.rSys i (Θ 0) = sys.rSys i w₀; dsimp only [Θ]; exact congrArg (sys.rSys i) hΘ_zero, ?_⟩
  intro R' hR'1 hR'R
  exact renConstructPre K hST hR1 hR'1 hR'R sys hw₀_le hw₀_nn hη_le hw₀_one hw₀_poly
    hz'U hz'f Θ ΘInv hΘ_hol hΘInv_hol hΘ_L hΘ_R hΘ_UT hΘ_zero hΘ_ct hΘInv_ct
    hP1_Θ hP2_Θ hPJ_Θ

end Catlin.C87.W7b

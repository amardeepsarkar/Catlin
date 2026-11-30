import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.FourierSobolev.KN.ChartSobolev
import Catlin.C83.W9a.FrameDbar
import Catlin.C83.W9a.GreenScalar
import Catlin.C83.W9a.BidegreeParameter
import Catlin.Standard.Algebra.GramSchmidt
import Catlin.Standard.Calculus.SmoothUrysohn
import Catlin.Standard.Calculus.ChangeOfVariables
import Catlin.Standard.Calculus.RegularValue
import Catlin.Standard.Calculus.FundamentalLemma
import Catlin.Standard.DbarTheory.Friedrichs
import Catlin.Standard.Holomorphic.ExteriorCalculus
import CConvexGromov.Standard.KohnNirenberg.Cover

/-!
# Catlin.Standard.FourierSobolev.KN.BoundaryCoords

Clean (`W9c`-free) chart differential representations of `S.dbar`, `S.vartheta`, and `S.Q1`
in an admissible system `sys : AdmissibleSystem S`, the normal algebra identity
`S1ᴴ * S1 + S2ᴴ * S2 = 1`, the local-defining-function-independent normal vanishing predicate
`VanishesNormalIntrinsic`, and the local upper bound `ε ≤ 1` (`pf-p10-kn-boundaryCoords`).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ComplexConjugate ENNReal Topology

namespace Catlin.Standard.FourierSobolev.KN.BoundaryCoords

section ChartDiffOperators

/-- Tangential coordinate partial derivative `∂_{x'_i} g` on `C87.ChartSpace n`. -/
noncomputable def chartTanDeriv {n : ℕ} (i : Fin (2 * n - 1))
    (g : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ g y

/-- Normal coordinate partial derivative `∂_t g` (`y_{2n} = t`) on `C87.ChartSpace n`. -/
noncomputable def chartNormDeriv {n : ℕ} (hn : 1 ≤ n)
    (g : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n) : ℂ :=
  C87.partialChart (C87.chartNormalIdx hn) g y

/-- First-order chart matrices for `S.dbar` (`q → q + 1`) and `S.vartheta` (`q → q - 1`) in the
adapted coframe `sys.coframe`. -/
structure ChartDiffData (n p q : ℕ) where
  S1 : Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ
  S2 : Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ
  D1Tan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ
  D1Zero : C87.ChartSpace n → Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ
  D2Tan : Fin (2 * n - 1) → C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ
  D2Zero : C87.ChartSpace n → Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ

/-- Chart expression for `(S.dbar u)` in `sys.coframe`:
`(D1 v)_a = aFn * (S1 v_t)_a + ∑_i (D1Tan i ∂_{x'_i} v)_a + (D1Zero v)_a`. -/
noncomputable def evalChartD1 {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (data : ChartDiffData n p q)
    (v : FormIdx n p q → C87.ChartSpace n → ℂ) (a : FormIdx n p (q + 1))
    (y : C87.ChartSpace n) : ℂ :=
  (sys.aFn y : ℂ) * (data.S1.mulVec (fun b => chartNormDeriv S.hn (v b) y)) a +
    (∑ i : Fin (2 * n - 1), (data.D1Tan i y).mulVec (fun b => chartTanDeriv i (v b) y) a) +
    (data.D1Zero y).mulVec (fun b => v b y) a

/-- Chart expression for `(S.vartheta u)` in `sys.coframe`:
`(D2 v)_a = aFn * (S2 v_t)_a + ∑_i (D2Tan i ∂_{x'_i} v)_a + (D2Zero v)_a`. -/
noncomputable def evalChartD2 {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (data : ChartDiffData n p q)
    (v : FormIdx n p q → C87.ChartSpace n → ℂ) (a : FormIdx n p (q - 1))
    (y : C87.ChartSpace n) : ℂ :=
  (sys.aFn y : ℂ) * (data.S2.mulVec (fun b => chartNormDeriv S.hn (v b) y)) a +
    (∑ i : Fin (2 * n - 1), (data.D2Tan i y).mulVec (fun b => chartTanDeriv i (v b) y) a) +
    (data.D2Zero y).mulVec (fun b => v b y) a

end ChartDiffOperators

section NormalVanishingHelpers

private lemma exists_pos_fderiv_eq_smul_of_isDefiningOn {n : ℕ}
    {Ω Vr Vρ : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n} (hzfr : z ∈ frontier Ω)
    {r ρ : Cn n → ℝ} (hr : IsDefiningOn Ω Vr r) (hzVr : z ∈ Vr)
    (hρ : IsDefiningOn Ω Vρ ρ) (hzVρ : z ∈ Vρ) :
    ∃ c : ℝ, 0 < c ∧ fderiv ℝ ρ z = c • fderiv ℝ r z := by
  have hrz : r z = 0 := (C83.W9.isDefiningOn_mem_frontier_iff hΩ hr hzVr).mp hzfr
  have hρz : ρ z = 0 := (C83.W9.isDefiningOn_mem_frontier_iff hΩ hρ hzVρ).mp hzfr
  have hdiffr : DifferentiableAt ℝ r z :=
    (hr.smooth.differentiableOn (by simp)).differentiableAt (hr.isOpen.mem_nhds hzVr)
  have hdiffρ : DifferentiableAt ℝ ρ z :=
    (hρ.smooth.differentiableOn (by simp)).differentiableAt (hρ.isOpen.mem_nhds hzVρ)
  let W : Set (Cn n) := Vr ∩ Vρ
  have hW_open : IsOpen W := hr.isOpen.inter hρ.isOpen
  have hzW : z ∈ W := ⟨hzVr, hzVρ⟩
  have hneg_le : ∀ v : Cn n, fderiv ℝ r z v < 0 → fderiv ℝ ρ z v ≤ 0 := by
    intro v hv_lt
    let γ : ℝ → Cn n := fun t => z + t • v
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ0 : γ 0 = z := by simp [γ]
    have hγ_deriv : HasDerivAt γ v 0 := by
      simpa [γ, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
    have hr_deriv : HasDerivAt (r ∘ γ) (fderiv ℝ r z v) 0 := by
      have h0 : HasFDerivAt r (fderiv ℝ r z) (γ 0) := by rw [hγ0]; exact hdiffr.hasFDerivAt
      exact h0.comp_hasDerivAt 0 hγ_deriv
    have hρ_deriv : HasDerivAt (ρ ∘ γ) (fderiv ℝ ρ z v) 0 := by
      have h0 : HasFDerivAt ρ (fderiv ℝ ρ z) (γ 0) := by rw [hγ0]; exact hdiffρ.hasFDerivAt
      exact h0.comp_hasDerivAt 0 hγ_deriv
    have hr_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (r ∘ γ) 0 t < 0 := by
      have ht := (hasDerivAt_iff_tendsto_slope.mp hr_deriv).mono_left
        (nhdsWithin_mono 0 (fun t (ht : (0 : ℝ) < t) => ne_of_gt ht))
      exact ht.eventually (isOpen_Iio.mem_nhds hv_lt)
    have hW_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ W := by
      have ht : Filter.Tendsto γ (𝓝 (0 : ℝ)) (𝓝 z) := hγ0 ▸ hγ_cont.continuousAt.tendsto
      exact (ht.eventually (hW_open.mem_nhds hzW)).filter_mono nhdsWithin_le_nhds
    have hρ_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (ρ ∘ γ) 0 t ≤ 0 := by
      filter_upwards [hr_slope, hW_ev, self_mem_nhdsWithin] with t hsl htW ht_pos
      have ht_pos' : (0 : ℝ) < t := ht_pos
      have hr_neg : r (γ t) < 0 := by
        simp only [slope_def_field, Function.comp_apply, hγ0, hrz, sub_zero,
          div_lt_iff₀ ht_pos'] at hsl
        simpa using hsl
      have hρ_neg : ρ (γ t) < 0 := (hρ.mem_iff (γ t) htW.2).mp ((hr.mem_iff (γ t) htW.1).mpr hr_neg)
      simp only [slope_def_field, Function.comp_apply, hγ0, hρz, sub_zero]
      exact (div_neg_of_neg_of_pos hρ_neg ht_pos').le
    have htend : Filter.Tendsto (slope (ρ ∘ γ) 0) (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ ρ z v)) :=
      (hasDerivAt_iff_tendsto_slope.mp hρ_deriv).mono_left
        (nhdsWithin_mono 0 (fun t (ht : (0 : ℝ) < t) => ne_of_gt ht))
    exact le_of_tendsto htend hρ_slope
  obtain ⟨u₀, hu₀_lt⟩ : ∃ u₀ : Cn n, fderiv ℝ r z u₀ < 0 := by
    have hne : fderiv ℝ r z ≠ 0 := hr.dr_ne z hzVr
    obtain ⟨w, hw⟩ : ∃ w : Cn n, fderiv ℝ r z w ≠ 0 := by
      by_contra hall
      exact hne (ContinuousLinearMap.ext fun w => not_ne_iff.mp fun h => hall ⟨w, h⟩)
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · exact ⟨w, hlt⟩
    · exact ⟨-w, by rw [map_neg]; linarith⟩
  have hker : ∀ v : Cn n, fderiv ℝ r z v = 0 → fderiv ℝ ρ z v = 0 := by
    intro v hv0
    have hle : fderiv ℝ ρ z v ≤ 0 := by
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), fderiv ℝ ρ z (v + ε • u₀) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        apply hneg_le
        rw [map_add, map_smul, smul_eq_mul, hv0, zero_add]
        exact mul_neg_of_pos_of_neg hε hu₀_lt
      have htend : Filter.Tendsto (fun ε : ℝ => fderiv ℝ ρ z v + ε * fderiv ℝ ρ z u₀)
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ ρ z v)) := by
        have hcont : Continuous (fun ε : ℝ => fderiv ℝ ρ z v + ε * fderiv ℝ ρ z u₀) := by fun_prop
        simpa using ((hcont.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [hev] with ε hε
      simpa [map_add, map_smul, smul_eq_mul] using hε
    have hge : 0 ≤ fderiv ℝ ρ z v := by
      have hnegv : fderiv ℝ r z (-v) = 0 := by simp [hv0]
      have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), fderiv ℝ ρ z (-v + ε • u₀) ≤ 0 := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        apply hneg_le
        rw [map_add, map_smul, smul_eq_mul, hnegv, zero_add]
        exact mul_neg_of_pos_of_neg hε hu₀_lt
      have htend : Filter.Tendsto (fun ε : ℝ => fderiv ℝ ρ z (-v) + ε * fderiv ℝ ρ z u₀)
          (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ ρ z (-v))) := by
        have hcont : Continuous (fun ε : ℝ => fderiv ℝ ρ z (-v) + ε * fderiv ℝ ρ z u₀) := by fun_prop
        simpa using ((hcont.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
      have hle_neg : fderiv ℝ ρ z (-v) ≤ 0 := by
        refine le_of_tendsto htend ?_
        filter_upwards [hev] with ε hε
        simpa [map_add, map_smul, smul_eq_mul] using hε
      rw [map_neg] at hle_neg
      linarith
    exact le_antisymm hle hge
  let c : ℝ := fderiv ℝ ρ z u₀ / fderiv ℝ r z u₀
  have hfeq : fderiv ℝ ρ z = c • fderiv ℝ r z := by
    ext x
    let α : ℝ := fderiv ℝ r z x / fderiv ℝ r z u₀
    have hsub0 : fderiv ℝ r z (x - α • u₀) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul]
      dsimp [α]
      field_simp [hu₀_lt.ne]
      ring
    have hρ0 := hker (x - α • u₀) hsub0
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hρ0
    simp only [smul_apply, smul_eq_mul]
    rw [hρ0]
    dsimp [α, c]
    field_simp [hu₀_lt.ne]
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hρ.dr_ne z hzVρ
    rw [hfeq, hc0, zero_smul]
  have hu₀_ρ : fderiv ℝ ρ z u₀ ≤ 0 := hneg_le u₀ hu₀_lt
  have hc_nonneg : 0 ≤ c := div_nonneg_of_nonpos hu₀_ρ hu₀_lt.le
  exact ⟨c, lt_of_le_of_ne hc_nonneg (Ne.symm hc_ne), hfeq⟩

private lemma covectorNormAt_ofReal_smul {n : ℕ} (G : Matrix (Fin n) (Fin n) ℂ)
    {c : ℝ} (hc : 0 ≤ c) (α : Cn n) :
    C83.W9.covectorNormAt G ((c : ℂ) • α) = c * C83.W9.covectorNormAt G α := by
  unfold C83.W9.covectorNormAt C87.metricNormAt C87.metricNormSqAt
  rw [C87.metricInnerAt_smul_left, C87.metricInnerAt_smul_right, Complex.conj_ofReal,
    ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self hc]

end NormalVanishingHelpers

section MatrixS1S2Helpers

private def chartS1 (n p q : ℕ) : Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
  open Classical in
  if hn : 1 ≤ n then
    fun a b =>
      if a.1 = b.1 ∧ (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) ∈ a.2.1 ∧
          a.2.1.erase ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ = b.2.1 then
        (-1 : ℂ) ^ (p + q)
      else 0
  else 0

private def chartS2 (n p q : ℕ) : Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
  open Classical in
  if hn : 1 ≤ n then
    if _hq : 1 ≤ q then
      fun a b =>
        if a.1 = b.1 ∧ (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin n) ∉ a.2.1 ∧
            Insert.insert ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ a.2.1 = b.2.1 then
          (-1 : ℂ) ^ (p + q)
        else 0
    else 0
  else 0

private lemma chartS1_mul_conj_add_chartS2 {n p q : ℕ} (hn : 1 ≤ n) (hq1 : 1 ≤ q) :
    (chartS1 n p q).conjTranspose * chartS1 n p q +
      (chartS2 n p q).conjTranspose * chartS2 n p q = 1 := by
  classical
  let ν : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hsign : starRingEnd ℂ ((-1 : ℂ) ^ (p + q)) * (-1 : ℂ) ^ (p + q) = 1 := by
    have hconj : starRingEnd ℂ ((-1 : ℂ) ^ (p + q)) = (-1 : ℂ) ^ (p + q) := by
      simp
    rw [hconj, ← pow_add, ← two_mul, pow_mul]
    norm_num
  ext b b'
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Matrix.one_apply]
  by_cases hmem : ν ∈ b.2.1
  · have h1 : (∑ a : FormIdx n p (q + 1),
        starRingEnd ℂ (chartS1 n p q a b) * chartS1 n p q a b') = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬ (a.1 = b.1 ∧ ν ∈ a.2.1 ∧ a.2.1.erase ν = b.2.1) := by
        rintro ⟨_, _, her⟩
        exact Finset.notMem_erase ν a.2.1 (her.symm ▸ hmem)
      simp [chartS1, hn, ν, hnot]
    let K : MultiIdx n (q - 1) := MultiIdx.erasePred b.2 ν hmem
    let a₀ : FormIdx n p (q - 1) := (b.1, K)
    have hnotK : ν ∉ K.1 := MultiIdx.notMem_erasePred b.2 ν hmem
    have hinsK : Insert.insert ν K.1 = b.2.1 := Finset.insert_erase hmem
    have h2 : (∑ a : FormIdx n p (q - 1),
        starRingEnd ℂ (chartS2 n p q a b) * chartS2 n p q a b') =
        if b = b' then 1 else 0 := by
      rw [Finset.sum_eq_single a₀]
      · have ha₀b : a₀.1 = b.1 ∧ ν ∉ a₀.2.1 ∧ Insert.insert ν a₀.2.1 = b.2.1 :=
          ⟨rfl, hnotK, hinsK⟩
        simp only [chartS2, hn, hq1, ↓reduceDIte]
        rw [ite_eq_left ha₀b]
        by_cases hbb' : b = b'
        · subst hbb'
          rw [ite_eq_left ha₀b, ite_eq_left rfl]
          exact hsign
        · have ha₀b' : ¬ (a₀.1 = b'.1 ∧ ν ∉ a₀.2.1 ∧ Insert.insert ν a₀.2.1 = b'.2.1) := by
            rintro ⟨h1', _, h3'⟩
            apply hbb'
            ext : 1
            · exact h1'
            · exact Subtype.ext (hinsK.symm.trans h3')
          rw [ite_eq_right ha₀b', mul_zero, ite_eq_right hbb']
      · intro a _ ha_ne
        have hnot : ¬ (a.1 = b.1 ∧ ν ∉ a.2.1 ∧ Insert.insert ν a.2.1 = b.2.1) := by
          rintro ⟨h1', h2', h3'⟩
          apply ha_ne
          ext : 1
          · exact h1'
          · apply Subtype.ext
            calc a.2.1 = (Insert.insert ν a.2.1).erase ν := (Finset.erase_insert h2').symm
              _ = b.2.1.erase ν := by rw [h3']
              _ = K.1 := rfl
        simp [chartS2, hn, hq1, ν, hnot]
      · intro habs
        exact absurd (Finset.mem_univ a₀) habs
    rw [h1, zero_add, h2]
  · have h2 : (∑ a : FormIdx n p (q - 1),
        starRingEnd ℂ (chartS2 n p q a b) * chartS2 n p q a b') = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      have hnot : ¬ (a.1 = b.1 ∧ ν ∉ a.2.1 ∧ Insert.insert ν a.2.1 = b.2.1) := by
        rintro ⟨_, _, hins⟩
        exact hmem (hins ▸ Finset.mem_insert_self ν a.2.1)
      simp [chartS2, hn, hq1, ν, hnot]
    let L : MultiIdx n (q + 1) := MultiIdx.insert ν b.2 hmem
    let a₀ : FormIdx n p (q + 1) := (b.1, L)
    have hmemL : ν ∈ L.1 := MultiIdx.mem_insert_self ν b.2 hmem
    have herL : L.1.erase ν = b.2.1 := Finset.erase_insert hmem
    have h1 : (∑ a : FormIdx n p (q + 1),
        starRingEnd ℂ (chartS1 n p q a b) * chartS1 n p q a b') =
        if b = b' then 1 else 0 := by
      rw [Finset.sum_eq_single a₀]
      · have ha₀b : a₀.1 = b.1 ∧ ν ∈ a₀.2.1 ∧ a₀.2.1.erase ν = b.2.1 :=
          ⟨rfl, hmemL, herL⟩
        simp only [chartS1, hn, ↓reduceDIte]
        rw [ite_eq_left ha₀b]
        by_cases hbb' : b = b'
        · subst hbb'
          rw [ite_eq_left ha₀b, ite_eq_left rfl]
          exact hsign
        · have ha₀b' : ¬ (a₀.1 = b'.1 ∧ ν ∈ a₀.2.1 ∧ a₀.2.1.erase ν = b'.2.1) := by
            rintro ⟨h1', _, h3'⟩
            apply hbb'
            ext : 1
            · exact h1'
            · exact Subtype.ext (herL.symm.trans h3')
          rw [ite_eq_right ha₀b', mul_zero, ite_eq_right hbb']
      · intro a _ ha_ne
        have hnot : ¬ (a.1 = b.1 ∧ ν ∈ a.2.1 ∧ a.2.1.erase ν = b.2.1) := by
          rintro ⟨h1', h2', h3'⟩
          apply ha_ne
          ext : 1
          · exact h1'
          · apply Subtype.ext
            calc a.2.1 = Insert.insert ν (a.2.1.erase ν) := (Finset.insert_erase h2').symm
              _ = Insert.insert ν b.2.1 := by rw [h3']
              _ = L.1 := rfl
        simp [chartS1, hn, ν, hnot]
      · intro habs
        exact absurd (Finset.mem_univ a₀) habs
    rw [h1, h2, add_zero]

end MatrixS1S2Helpers

section ChartDifferentialCalculus

private lemma contDiffOn_fderiv_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (v : E) :
    ContDiffOn ℝ ∞ (fun x => fderiv ℝ f x v) U := by
  exact ((hf.fderivWithin hU.uniqueDiffOn (by simp)).clm_apply (contDiffOn_const (c := v))).congr
    fun x hx => by simp [fderivWithin_of_isOpen hU hx]

private lemma contDiffOn_partialChart {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set (C87.ChartSpace n)} (hU : IsOpen U) {g : C87.ChartSpace n → F}
    (hg : ContDiffOn ℝ ∞ g U) (i : Fin (2 * n)) :
    ContDiffOn ℝ ∞ (C87.partialChart i g) U :=
  contDiffOn_fderiv_apply hU hg (C87.chartBasisVec n i)

private lemma partialChart_conj {n : ℕ} (i : Fin (2 * n)) (g : C87.ChartSpace n → ℂ)
    {y : C87.ChartSpace n} (hg : DifferentiableAt ℝ g y) :
    C87.partialChart i (fun w => conj (g w)) y = conj (C87.partialChart i g y) := by
  change fderiv ℝ (Complex.conjCLE ∘ g) y (C87.chartBasisVec n i) =
    conj (fderiv ℝ g y (C87.chartBasisVec n i))
  have hcomp := fderiv_comp y Complex.conjCLE.differentiableAt hg
  rw [hcomp, Complex.conjCLE.fderiv]
  rfl

private lemma chartCoordCLM_chartBasisVec {n : ℕ} (hn : 1 ≤ n) (j i : Fin (2 * n)) :
    C87.chartCoordCLM n j (C87.chartBasisVec n i) = if i = j then 1 else 0 := by
  by_cases hj : j.1 < 2 * n - 1
  · by_cases hi : i.1 < 2 * n - 1
    · by_cases hij : i = j
      · subst hij
        simp [C87.chartCoordCLM, C87.chartBasisVec, hi]
      · have hne : (⟨i.1, hi⟩ : Fin (2 * n - 1)) ≠ ⟨j.1, hj⟩ := fun h =>
          hij (Fin.ext (by simpa using congrArg Fin.val h))
        simp [C87.chartCoordCLM, C87.chartBasisVec, hj, hi, hij, hne]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp [C87.chartCoordCLM, C87.chartBasisVec, hj, hi, hij]
  · have hj_eq : j.1 = 2 * n - 1 := by have := j.isLt; omega
    by_cases hi : i.1 < 2 * n - 1
    · have hij : i ≠ j := fun h => by subst h; omega
      simp [C87.chartCoordCLM, C87.chartBasisVec, hj, hi, hij]
    · have hi_eq : i.1 = 2 * n - 1 := by have := i.isLt; omega
      have hij : i = j := Fin.ext (hi_eq.trans hj_eq.symm)
      simp [C87.chartCoordCLM, C87.chartBasisVec, hj, hij]

private lemma chartSpace_ext_coord {n : ℕ} (hn : 1 ≤ n) {u v : C87.ChartSpace n}
    (h : ∀ j : Fin (2 * n), C87.chartCoordCLM n j u = C87.chartCoordCLM n j v) : u = v := by
  ext α
  · have hα := h ⟨α.1, by have := α.isLt; omega⟩
    have hlt : (⟨α.1, by have := α.isLt; omega⟩ : Fin (2 * n)).1 < 2 * n - 1 := α.isLt
    simpa [C87.chartCoordCLM, hlt] using hα
  · have h2 := h ⟨2 * n - 1, by omega⟩
    have hnot : ¬ (⟨2 * n - 1, by omega⟩ : Fin (2 * n)).1 < 2 * n - 1 := by simp
    simpa [C87.chartCoordCLM, hnot] using h2

private lemma chartSpace_basis_decomp {n : ℕ} (hn : 1 ≤ n) (v : C87.ChartSpace n) :
    v = ∑ i : Fin (2 * n), C87.chartCoordCLM n i v • C87.chartBasisVec n i := by
  apply chartSpace_ext_coord hn
  intro j
  rw [map_sum]
  simp_rw [map_smul, smul_eq_mul, chartCoordCLM_chartBasisVec hn j]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (fun h => absurd (Finset.mem_univ j) h)]
  simp

private lemma bCoeff_pushforward_applyBar {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (j : Fin n) {f : Cn n → ℂ} {g : C87.ChartSpace n → ℂ} {y : C87.ChartSpace n}
    (hy : y ∈ sys.Ψ '' O) (heq : ∀ w ∈ O, f w = g (sys.Ψ w))
    (hg_diff : DifferentiableAt ℝ g y) :
    (sys.L j).applyBar f (sys.Ψinv y) = ∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i g y := by
  obtain ⟨w₀, hw₀O, hyw₀⟩ := hy
  have hzO : sys.Ψinv y ∈ O := by rw [← hyw₀, sys.left_inv w₀ (hO_sub hw₀O)]; exact hw₀O
  have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub ⟨w₀, hw₀O, hyw₀⟩
  have hΨz : sys.Ψ (sys.Ψinv y) = y := sys.right_inv hy_Uc
  have hdiff_Ψ : DifferentiableAt ℝ sys.Ψ (sys.Ψinv y) :=
    (sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds (hO_sub hzO))
  have hdiff_g' : DifferentiableAt ℝ g (sys.Ψ (sys.Ψinv y)) := by rw [hΨz]; exact hg_diff
  have hev : f =ᶠ[𝓝 (sys.Ψinv y)] g ∘ sys.Ψ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O, hO.mem_nhds hzO, fun w hw => heq w hw⟩
  have hfd : fderiv ℝ f (sys.Ψinv y) = (fderiv ℝ g y).comp (fderiv ℝ sys.Ψ (sys.Ψinv y)) := by
    rw [hev.fderiv_eq, fderiv_comp (sys.Ψinv y) hdiff_g' hdiff_Ψ, hΨz]
  have heval : ∀ v : Cn n, fderiv ℝ f (sys.Ψinv y) v =
      ∑ i : Fin (2 * n),
        (C87.chartCoordCLM n i (fderiv ℝ sys.Ψ (sys.Ψinv y) v) : ℂ) * C87.partialChart i g y := by
    intro v
    rw [hfd, ContinuousLinearMap.comp_apply]
    conv_lhs => rw [chartSpace_basis_decomp S.hn (fderiv ℝ sys.Ψ (sys.Ψinv y) v)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Complex.real_smul]
    rfl
  rw [VField.applyBar_eq_dzbarDir]
  change (1 / 2 : ℂ) *
      (fderiv ℝ f (sys.Ψinv y) (sys.L j (sys.Ψinv y)) +
        Complex.I * fderiv ℝ f (sys.Ψinv y) (Complex.I • sys.L j (sys.Ψinv y))) =
    ∑ i : Fin (2 * n), sys.bCoeff j i y * C87.partialChart i g y
  rw [heval (sys.L j (sys.Ψinv y)), heval (Complex.I • sys.L j (sys.Ψinv y)),
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [C83.W9.AdmissibleSystem.bCoeff]
  ring

private lemma contDiffOn_ofCoeff {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : U ⊆ sys.Uc)
    {c : PQForm n p q} (hc : ContDiffOn ℝ ∞ c U) :
    ContDiffOn ℝ ∞ (sys.ofCoeff c) U := by
  rw [show ContDiffOn ℝ ∞ (sys.ofCoeff c) U ↔
      ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ (PQForm.coeff (sys.ofCoeff c) IJ.1 IJ.2) U from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  have hdet : ∀ z ∈ U, (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
    fun z hz => (sys.orthonormal_L (hU hz)).det_frameMatrix_ne_zero
  have hco : ∀ a i : Fin n,
      ContDiffOn ℝ ∞ (fun z => (C87.frameMatrix fun b => sys.L b z)⁻¹ a i) U := fun a i =>
    Catlin.Standard.Holomorphic.contDiffOn_dualCoframeAt
      (fun b => (sys.smooth_L b).mono hU) hdet a i
  have hcIJ : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ContDiffOn ℝ ∞ (PQForm.coeff c I J) U :=
    fun I J => (contDiffOn_piLp (𝕜 := ℝ) 2).mp hc (I, J)
  rintro ⟨I, J⟩
  have hdet1 : ∀ I' : MultiIdx n p, ContDiffOn ℝ ∞
      (fun z => ((C87.frameMatrix fun b => sys.L b z)⁻¹.submatrix I'.toTuple I.toTuple).det) U := by
    intro I'
    have heq : (fun z => ((C87.frameMatrix fun b => sys.L b z)⁻¹.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, (C87.frameMatrix fun b => sys.L b z)⁻¹ (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hco _ _)
  have hdet2 : ∀ J' : MultiIdx n q, ContDiffOn ℝ ∞
      (fun z => (((C87.frameMatrix fun b => sys.L b z)⁻¹.map conj).submatrix J'.toTuple J.toTuple).det) U := by
    intro J'
    have heq : (fun z => (((C87.frameMatrix fun b => sys.L b z)⁻¹.map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, conj ((C87.frameMatrix fun b => sys.L b z)⁻¹ (J'.toTuple (σ r)) (J.toTuple r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hco _ _))
  have heq : PQForm.coeff (sys.ofCoeff c) I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff c I' J' z *
          ((C87.frameMatrix fun b => sys.L b z)⁻¹.submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun b => sys.L b z)⁻¹.map conj).submatrix J'.toTuple J.toTuple).det := rfl
  rw [heq]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((hcIJ I' J').mul (hdet1 I')).mul (hdet2 J')

private lemma contDiffOn_coeffIJ {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u O) (I : MultiIdx n p) (J : MultiIdx n q) :
    ContDiffOn ℝ ∞ (sys.coeffIJ u I J) O := by
  have hL : ∀ r c : Fin n,
      ContDiffOn ℝ ∞ (fun z => (C87.frameMatrix fun b => sys.L b z) r c) O := fun r c =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp ((sys.smooth_L c).mono hO_sub) r
  have hL_conj : ∀ r c : Fin n,
      ContDiffOn ℝ ∞ (fun z => conj ((C87.frameMatrix fun b => sys.L b z) r c)) O := fun r c =>
    Complex.conjCLE.contDiff.comp_contDiffOn (hL r c)
  have huIJ : ∀ I' J', ContDiffOn ℝ ∞ (PQForm.coeff u I' J') O := fun I' J' =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hu (I', J')
  have hdet1 : ∀ I' : MultiIdx n p, ContDiffOn ℝ ∞
      (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det) O := by
    intro I'
    have heq : (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin p, (C87.frameMatrix fun b => sys.L b z) (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hL _ _)
  have hdet2 : ∀ J' : MultiIdx n q, ContDiffOn ℝ ∞
      (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det) O := by
    intro J'
    have heq : (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin q, conj ((C87.frameMatrix fun b => sys.L b z) (J'.toTuple (σ r)) (J.toTuple r)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hL_conj _ _)
  have heq : sys.coeffIJ u I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff u I' J' z *
          ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det := by
    funext z
    simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff,
      C87.frameCoeff, C87.exteriorMap]
  rw [heq]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((huIJ I' J').mul (hdet1 I')).mul (hdet2 J')

private noncomputable def basisForm {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (I : MultiIdx n p) (J : MultiIdx n q) : PQForm n p q :=
  sys.ofCoeff (PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then 1 else 0)

private lemma contDiffOn_basisForm {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (I : MultiIdx n p) (J : MultiIdx n q) :
    ContDiffOn ℝ ∞ (basisForm S sys I J) sys.Uc := by
  have hc : ContDiffOn ℝ ∞ (PQForm.ofCoeff (fun I' J' (_ : Cn n) =>
      if I' = I ∧ J' = J then (1 : ℂ) else 0)) sys.Uc := by
    rw [show ContDiffOn ℝ ∞ _ sys.Uc ↔ ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ _ sys.Uc from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    intro _; exact contDiffOn_const
  exact contDiffOn_ofCoeff sys Set.Subset.rfl hc

private noncomputable def chartD1Tan {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (i : Fin (2 * n - 1)) (y : C87.ChartSpace n) :
    Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
  open Classical in
  fun a b =>
    if a.1 = b.1 then
      ∑ j ∈ a.2.1.attach,
        if a.2.1.erase j.1 = b.2.1 then
          koszulSign p * wedgeSign a.2.1 j.1 *
            sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y
        else 0
    else 0

private noncomputable def chartD1Zero {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (y : C87.ChartSpace n) :
    Matrix (FormIdx n p (q + 1)) (FormIdx n p q) ℂ :=
  fun a b => sys.coeffIJ (C87.dbarCoord (basisForm S sys b.1 b.2)) a.1 a.2 (sys.Ψinv y)

private noncomputable def chartD2Tan {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (i : Fin (2 * n - 1)) (y : C87.ChartSpace n) :
    Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
  match q with
  | 0 => 0
  | r + 1 => fun b a => -conj (chartD1Tan S sys (q := r) i y a b)

private noncomputable def chartD2Zero {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (y : C87.ChartSpace n) :
    Matrix (FormIdx n p (q - 1)) (FormIdx n p q) ℂ :=
  match q with
  | 0 => 0
  | r + 1 =>
    fun b a =>
      conj (chartD1Zero S sys (q := r) y a b) -
        conj ((sys.tildeKappa y : ℂ)⁻¹ *
          (∑ i : Fin (2 * n - 1),
              C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
                (fun w => chartD1Tan S sys (q := r) i w a b * (sys.tildeKappa w : ℂ)) y +
            C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) * chartS1 n p r a b * (sys.tildeKappa w : ℂ)) y))

private noncomputable def chartData {n : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (p q : ℕ) : ChartDiffData n p q where
  S1 := chartS1 n p q
  S2 := chartS2 n p q
  D1Tan := chartD1Tan S sys
  D1Zero := chartD1Zero S sys
  D2Tan := chartD2Tan S sys
  D2Zero := chartD2Zero S sys

private lemma contDiffOn_chartD1Tan {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (i : Fin (2 * n - 1))
    (a : FormIdx n p (q + 1)) (b : FormIdx n p q) :
    ContDiffOn ℝ ∞ (fun y => chartD1Tan S sys i y a b) (sys.Ψ '' sys.Uc) := by
  classical
  by_cases h1 : a.1 = b.1
  · have heq : (fun y => chartD1Tan S sys i y a b) =
        fun y => ∑ j ∈ a.2.1.attach,
          if a.2.1.erase j.1 = b.2.1 then
            koszulSign p * wedgeSign a.2.1 j.1 *
              sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y
          else 0 := funext fun y => by simp [chartD1Tan, h1]
    rw [heq]
    refine ContDiffOn.sum fun j _ => ?_
    by_cases h2 : a.2.1.erase j.1 = b.2.1
    · have heq' : (fun y => if a.2.1.erase j.1 = b.2.1 then
          koszulSign p * wedgeSign a.2.1 j.1 *
            sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y else 0) =
          fun y => koszulSign p * wedgeSign a.2.1 j.1 *
            sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y :=
        funext fun y => ite_eq_left h2
      rw [heq']
      exact contDiffOn_const.mul (sys.contDiffOn_bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩)
    · simp [h2]; exact contDiffOn_const
  · have heq : (fun y => chartD1Tan S sys i y a b) = 0 := funext fun y => by simp [chartD1Tan, h1]
    rw [heq]; exact contDiffOn_const

private lemma contDiffOn_chartD1Zero {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (a : FormIdx n p (q + 1)) (b : FormIdx n p q) :
    ContDiffOn ℝ ∞ (fun y => chartD1Zero S sys y a b) (sys.Ψ '' sys.Uc) := by
  have hdb : ContDiffOn ℝ ∞ (C87.dbarCoord (basisForm S sys b.1 b.2)) sys.Uc :=
    C87.contDiffOn_dbarCoord_top sys.isOpen_Uc (contDiffOn_basisForm S sys b.1 b.2)
  have hco := contDiffOn_coeffIJ sys Set.Subset.rfl hdb a.1 a.2
  exact hco.comp sys.smooth_Ψinv sys.mapsTo_Ψinv

private lemma contDiffOn_chartD2Tan {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (i : Fin (2 * n - 1))
    (b : FormIdx n p (q - 1)) (a : FormIdx n p q) :
    ContDiffOn ℝ ∞ (fun y => chartD2Tan S sys i y b a) (sys.Ψ '' sys.Uc) := by
  cases q with
  | zero => exact contDiffOn_const
  | succ r =>
    have heq : (fun y => chartD2Tan S sys i y b a) =
        fun y => -conj (chartD1Tan S sys (q := r) i y a b) := rfl
    rw [heq]
    exact (Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_chartD1Tan S sys i a b)).neg

private lemma contDiffOn_chartD2Zero {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (b : FormIdx n p (q - 1)) (a : FormIdx n p q) :
    ContDiffOn ℝ ∞ (fun y => chartD2Zero S sys y b a) (sys.Ψ '' sys.Uc) := by
  cases q with
  | zero => exact contDiffOn_const
  | succ r =>
    have hk : ContDiffOn ℝ ∞ (fun w => (sys.tildeKappa w : ℂ)) (sys.Ψ '' sys.Uc) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa
    have hk_inv : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)⁻¹) (sys.Ψ '' sys.Uc) :=
      hk.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hy).ne'
    have htan : ∀ i : Fin (2 * n - 1), ContDiffOn ℝ ∞ (fun y =>
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
          (fun w => chartD1Tan S sys (q := r) i w a b * (sys.tildeKappa w : ℂ)) y)
        (sys.Ψ '' sys.Uc) := fun i =>
      contDiffOn_partialChart sys.isOpen_image
        ((contDiffOn_chartD1Tan S sys i a b).mul hk) ⟨i.1, by have := i.isLt; omega⟩
    have haFn_cd : ContDiffOn ℝ ∞ (fun w => (sys.aFn w : ℂ)) (sys.Ψ '' sys.Uc) :=
      Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn
    have hnorm : ContDiffOn ℝ ∞ (fun y =>
        C87.partialChart (C87.chartNormalIdx S.hn)
          (fun w => (sys.aFn w : ℂ) * chartS1 n p r a b * (sys.tildeKappa w : ℂ)) y)
        (sys.Ψ '' sys.Uc) :=
      contDiffOn_partialChart sys.isOpen_image
        ((haFn_cd.mul contDiffOn_const).mul hk) (C87.chartNormalIdx S.hn)
    have hdiv : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y : ℂ)⁻¹ *
        (∑ i : Fin (2 * n - 1),
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
              (fun w => chartD1Tan S sys (q := r) i w a b * (sys.tildeKappa w : ℂ)) y +
          C87.partialChart (C87.chartNormalIdx S.hn)
            (fun w => (sys.aFn w : ℂ) * chartS1 n p r a b * (sys.tildeKappa w : ℂ)) y))
        (sys.Ψ '' sys.Uc) :=
      hk_inv.mul ((ContDiffOn.sum fun i _ => htan i).add hnorm)
    have heq : (fun y => chartD2Zero S sys y b a) =
        fun y => conj (chartD1Zero S sys (q := r) y a b) -
          conj ((sys.tildeKappa y : ℂ)⁻¹ *
            (∑ i : Fin (2 * n - 1),
                C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
                  (fun w => chartD1Tan S sys (q := r) i w a b * (sys.tildeKappa w : ℂ)) y +
              C87.partialChart (C87.chartNormalIdx S.hn)
                (fun w => (sys.aFn w : ℂ) * chartS1 n p r a b * (sys.tildeKappa w : ℂ)) y)) := rfl
    rw [heq]
    exact (Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_chartD1Zero S sys a b)).sub
      (Complex.conjCLE.contDiff.comp_contDiffOn hdiv)

private lemma koszulSign_mul_wedgeSign_normalIdx {n p q : ℕ} (S : C83.W9.Setting n)
    (a : MultiIdx n (q + 1)) (hmem : S.normalIdx ∈ a.1) :
    koszulSign p * wedgeSign a.1 S.normalIdx = (-1 : ℂ) ^ (p + q) := by
  have heq : wedgeSign a.1 S.normalIdx = wedgeSign (a.1.erase S.normalIdx) S.normalIdx := by
    simp [wedgeSign]
  rw [heq, S.wedgeSign_normalIdx_erase a hmem, koszulSign, pow_add]

private lemma neg_chartS1_succ_eq_chartS2 {n p r : ℕ} (hn : 1 ≤ n)
    (a : FormIdx n p (r + 1)) (b : FormIdx n p r) :
    -chartS1 n p r a b = chartS2 n p (r + 1) b a := by
  classical
  let ν : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have heq_cond : (a.1 = b.1 ∧ ν ∈ a.2.1 ∧ a.2.1.erase ν = b.2.1) ↔
      (b.1 = a.1 ∧ ν ∉ b.2.1 ∧ Insert.insert ν b.2.1 = a.2.1) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.symm, h3 ▸ Finset.notMem_erase ν a.2.1, by rw [← h3, Finset.insert_erase h2]⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1.symm, h3 ▸ Finset.mem_insert_self ν b.2.1, by rw [← h3, Finset.erase_insert h2]⟩
  simp only [chartS1, chartS2, hn, show 1 ≤ r + 1 from by omega, ↓reduceDIte]
  by_cases hcond : a.1 = b.1 ∧ ν ∈ a.2.1 ∧ a.2.1.erase ν = b.2.1
  · have hcond' : b.1 = a.1 ∧ ν ∉ b.2.1 ∧ Insert.insert ν b.2.1 = a.2.1 := heq_cond.mp hcond
    rw [ite_eq_left hcond, ite_eq_left hcond']
    rw [show p + (r + 1) = (p + r) + 1 by ring, pow_succ, mul_neg_one]
  · have hcond' : ¬ (b.1 = a.1 ∧ ν ∉ b.2.1 ∧ Insert.insert ν b.2.1 = a.2.1) :=
      fun h => hcond (heq_cond.mpr h)
    rw [ite_eq_right hcond, ite_eq_right hcond', neg_zero]

private lemma conj_chartS2 {n p q : ℕ} (b : FormIdx n p (q - 1)) (a : FormIdx n p q) :
    conj (chartS2 n p q b a) = chartS2 n p q b a := by
  classical
  dsimp only [chartS2]
  by_cases hn : 1 ≤ n <;> by_cases hq : 1 ≤ q <;> simp [hn, hq]
  split_ifs <;> simp

private lemma conj_chartS1 {n p q : ℕ} (a : FormIdx n p (q + 1)) (b : FormIdx n p q) :
    conj (chartS1 n p q a b) = chartS1 n p q a b := by
  classical
  dsimp only [chartS1]
  by_cases hn : 1 ≤ n <;> simp [hn]
  split_ifs <;> simp

private lemma isOpen_image_of_subset_aux {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) :
    IsOpen (sys.Ψ '' O) := by
  have heq : sys.Ψ '' O = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z, hzO, rfl⟩
      refine ⟨⟨z, hO_sub hzO, rfl⟩, ?_⟩
      change sys.Ψinv (sys.Ψ z) ∈ O
      rw [sys.left_inv z (hO_sub hzO)]
      exact hzO
    · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change sys.Ψinv (sys.Ψ z) ∈ O at hy
      rwa [sys.left_inv z hzUc] at hy
  rw [heq]
  exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hO

private lemma contDiffOn_exteriorMap {n p q : ℕ} {O : Set (Cn n)}
    {A B : Cn n → Matrix (Fin n) (Fin n) ℂ}
    (hA : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => A z i j) O)
    (hB : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => B z i j) O)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u O) :
    ContDiffOn ℝ ∞ (fun z => C87.exteriorMap (A z) (B z) (u z)) O := by
  rw [show ContDiffOn ℝ ∞ (fun z => C87.exteriorMap (A z) (B z) (u z)) O ↔
      ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞
        (fun z => FormFiber.coeff (C87.exteriorMap (A z) (B z) (u z)) IJ.1 IJ.2) O from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, J⟩
  have huIJ : ∀ (I' : MultiIdx n p) (J' : MultiIdx n q),
      ContDiffOn ℝ ∞ (PQForm.coeff u I' J') O := fun I' J' =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp hu (I', J')
  have hdetA : ∀ I' : MultiIdx n p,
      ContDiffOn ℝ ∞ (fun z => ((A z).submatrix I'.toTuple I.toTuple).det) O := by
    intro I'
    have heq : (fun z => ((A z).submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin p, A z (I'.toTuple (σ r)) (I.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hA _ _)
  have hdetB : ∀ J' : MultiIdx n q,
      ContDiffOn ℝ ∞ (fun z => ((B z).submatrix J'.toTuple J.toTuple).det) O := by
    intro J'
    have heq : (fun z => ((B z).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin q, B z (J'.toTuple (σ r)) (J.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hB _ _)
  have heq : (fun z => FormFiber.coeff (C87.exteriorMap (A z) (B z) (u z)) I J) =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff u I' J' z * ((A z).submatrix I'.toTuple I.toTuple).det *
          ((B z).submatrix J'.toTuple J.toTuple).det := by
    funext z; simp [C87.exteriorMap]
  rw [heq]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((huIJ I' J').mul (hdetA I')).mul (hdetB J')

private lemma evalChartD1_eq_tildeCoeff_dbar_on {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq : q ≤ n)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p q} (hu : C83.W9.SmoothUpToBoundaryW9 S.Ω O u)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (O ∩ S.Ω)) (a : FormIdx n p (q + 1)) :
    C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y =
      evalChartD1 S sys (chartData S sys p q) (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y := by
  classical
  have hOUc : O ∩ S.Ω ⊆ sys.Uc := Set.inter_subset_left.trans hO_sub
  have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hOUc hy
  have hy_Ω : y ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
    rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz.2, hO_sub hz.1⟩, rfl⟩
  rw [sys.image_inter_Ω] at hy_Ω
  have hy_neg : y.2 < 0 := hy_Ω.2
  have hO_open : IsOpen (O ∩ S.Ω) := hO.inter S.isOpen_Ω
  have hu_sub : C83.W9.SmoothUpToBoundaryW9 S.Ω (O ∩ S.Ω) u :=
    C83.W9.SmoothUpToBoundaryW9.mono_open hu Set.inter_subset_left
  have hu_cd : ContDiffOn ℝ ∞ u (O ∩ S.Ω) := by
    have hcd := hu_sub.contDiffOn_inter
    rwa [show (O ∩ S.Ω) ∩ S.Ω = O ∩ S.Ω by ext z; simp only [Set.mem_inter_iff]; tauto] at hcd
  let z := sys.Ψinv y
  have hz_mem : z ∈ O ∩ S.Ω := by
    dsimp only [z]
    rcases hy with ⟨w, hw, rfl⟩
    rw [sys.left_inv w (hO_sub hw.1)]
    exact hw
  have hframe := (C83.W9.frameDbar S sys ⟨hp, hq⟩ hO_open hOUc u).1 hu_cd z hz_mem
  simp only [C83.W9.tildeCoeff, hy_Uc, hy_neg.le, and_self, ↓reduceIte]
  rw [hframe.2 a.1 a.2]
  have hΨO_open : IsOpen (sys.Ψ '' (O ∩ S.Ω)) :=
    isOpen_image_of_subset_aux sys hO_open hOUc
  have hcoeff_eq : ∀ (I' : MultiIdx n p) (K' : MultiIdx n q),
      ∀ w ∈ O ∩ S.Ω,
        sys.coeffIJ u I' K' w = C83.W9.tildeCoeff sys u I' K' (sys.Ψ w) := by
    intro I' K' w hw
    have hw_Uc : sys.Ψ w ∈ sys.Ψ '' sys.Uc := ⟨w, hO_sub hw.1, rfl⟩
    have hw_neg : (sys.Ψ w).2 < 0 := by
      have : sys.Ψ w ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := ⟨w, ⟨hw.2, hO_sub hw.1⟩, rfl⟩
      rw [sys.image_inter_Ω] at this
      exact this.2
    simp only [C83.W9.tildeCoeff, hw_Uc, hw_neg.le, and_self, ↓reduceIte, sys.left_inv w (hO_sub hw.1)]
  have htilde_cd : ∀ b : FormIdx n p q,
      ContDiffOn ℝ ∞ (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') (sys.Ψ '' (O ∩ S.Ω)) := by
    intro b
    have hco : ContDiffOn ℝ ∞ (fun y' => sys.coeffIJ u b.1 b.2 (sys.Ψinv y')) (sys.Ψ '' (O ∩ S.Ω)) :=
      (contDiffOn_coeffIJ sys hOUc hu_cd b.1 b.2).comp
        (sys.smooth_Ψinv.mono (Set.image_mono hOUc))
        (fun y' hy' => by rcases hy' with ⟨w, hw, rfl⟩; rw [sys.left_inv w (hO_sub hw.1)]; exact hw)
    refine hco.congr fun y' hy' => ?_
    rcases hy' with ⟨w, hw, rfl⟩
    rw [sys.left_inv w (hO_sub hw.1)]
    exact (hcoeff_eq b.1 b.2 w hw).symm
  have hLbar_eq : ∀ (j : Fin n) (K' : MultiIdx n q),
      (sys.L j).applyBar (sys.coeffIJ u a.1 K') z =
        ∑ i : Fin (2 * n), sys.bCoeff j i y *
          C87.partialChart i (fun y' => C83.W9.tildeCoeff sys u a.1 K' y') y := by
    intro j K'
    have hg_diff : DifferentiableAt ℝ (fun y' => C83.W9.tildeCoeff sys u a.1 K' y') y :=
      ((htilde_cd (a.1, K')).differentiableOn (by simp)).differentiableAt (hΨO_open.mem_nhds hy)
    exact bCoeff_pushforward_applyBar sys hO_open hOUc j hy
      (fun w hw => hcoeff_eq a.1 K' w hw) hg_diff
  -- Split `Fin (2 * n)` into tangential (`Fin (2 * n - 1)`) and normal (`chartNormalIdx S.hn`)
  have hsplit : ∀ j : Fin n, ∀ K' : MultiIdx n q,
      (∑ i : Fin (2 * n), sys.bCoeff j i y *
          C87.partialChart i (fun y' => C83.W9.tildeCoeff sys u a.1 K' y') y) =
        (∑ i : Fin (2 * n - 1), sys.bCoeff j ⟨i.1, by have := i.isLt; omega⟩ y *
            chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u a.1 K' y') y) +
          sys.bCoeff j (C87.chartNormalIdx S.hn) y *
            chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 K' y') y := by
    intro j K'
    have hre : (∑ i : Fin (2 * n), sys.bCoeff j i y *
          C87.partialChart i (fun y' => C83.W9.tildeCoeff sys u a.1 K' y') y) =
        ∑ k : Fin ((2 * n - 1) + 1),
          sys.bCoeff j (Fin.cast (by have := S.hn; omega) k) y *
            C87.partialChart (Fin.cast (by have := S.hn; omega) k)
              (fun y' => C83.W9.tildeCoeff sys u a.1 K' y') y := by
      rw [← Fintype.sum_equiv (Fin.castOrderIso (by have := S.hn; omega : (2 * n - 1) + 1 = 2 * n)).toEquiv]
      intro k; rfl
    rw [hre, Fin.sum_univ_castSucc]
    congr 1
  -- Compute `evalChartD1` RHS
  dsimp only [evalChartD1, chartData]
  have hnorm_part : koszulSign p * ∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 *
      (sys.bCoeff j.1 (C87.chartNormalIdx S.hn) y *
        chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y) =
      (sys.aFn y : ℂ) * ((chartS1 n p q).mulVec
        (fun b => chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y)) a := by
    by_cases hmem : S.normalIdx ∈ a.2.1
    · have hsing : (∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 *
          (sys.bCoeff j.1 (C87.chartNormalIdx S.hn) y *
            chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y)) =
          wedgeSign a.2.1 S.normalIdx * ((sys.aFn y : ℂ) *
            chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase S.normalIdx hmem) y') y) := by
        rw [Finset.sum_eq_single ⟨S.normalIdx, hmem⟩]
        · rw [sys.bCoeff_normal_eq_aFn hy_Uc]
        · intro j _ hj_ne
          have hjn : j.1 ≠ S.normalIdx := fun h => hj_ne (Subtype.ext h)
          rw [sys.bCoeff_normal_tangential hjn hy_Uc, zero_mul, mul_zero]
        · intro h
          exact absurd (Finset.mem_attach _ ⟨S.normalIdx, hmem⟩) h
      rw [hsing, show koszulSign p * (wedgeSign a.2.1 S.normalIdx * ((sys.aFn y : ℂ) *
          chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase S.normalIdx hmem) y') y)) =
          (sys.aFn y : ℂ) * ((koszulSign p * wedgeSign a.2.1 S.normalIdx) *
            chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase S.normalIdx hmem) y') y) by ring,
        koszulSign_mul_wedgeSign_normalIdx S a.2 hmem]
      let b₀ : FormIdx n p q := (a.1, a.2.erase S.normalIdx hmem)
      have hb₀_sing : (chartS1 n p q).mulVec
          (fun b => chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y) a =
          (-1 : ℂ) ^ (p + q) * chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u b₀.1 b₀.2 y') y := by
        change (∑ b : FormIdx n p q, chartS1 n p q a b *
          chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y) = _
        rw [Finset.sum_eq_single b₀]
        · have hcond : a.1 = b₀.1 ∧ (⟨n - 1, Nat.sub_lt S.hn zero_lt_one⟩ : Fin n) ∈ a.2.1 ∧
              a.2.1.erase ⟨n - 1, Nat.sub_lt S.hn zero_lt_one⟩ = b₀.2.1 :=
            ⟨rfl, hmem, rfl⟩
          simp [chartS1, S.hn, hcond]
        · intro b _ hb_ne
          have hnot : ¬ (a.1 = b.1 ∧ (⟨n - 1, Nat.sub_lt S.hn zero_lt_one⟩ : Fin n) ∈ a.2.1 ∧
              a.2.1.erase ⟨n - 1, Nat.sub_lt S.hn zero_lt_one⟩ = b.2.1) := by
            rintro ⟨h1, _, h3⟩
            apply hb_ne; ext : 1; exact h1.symm; exact Subtype.ext h3.symm
          simp [chartS1, S.hn, hnot]
        · intro h; exact absurd (Finset.mem_univ b₀) h
      rw [hb₀_sing]
    · have hlhs0 : (∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 *
          (sys.bCoeff j.1 (C87.chartNormalIdx S.hn) y *
            chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hjn : j.1 ≠ S.normalIdx := fun h => hmem (h ▸ j.2)
        rw [sys.bCoeff_normal_tangential hjn hy_Uc, zero_mul, mul_zero]
      have hrhs0 : (chartS1 n p q).mulVec
          (fun b => chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y) a = 0 := by
        change (∑ b : FormIdx n p q, chartS1 n p q a b *
          chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y) = 0
        refine Finset.sum_eq_zero fun b _ => ?_
        have hnot : ¬ (a.1 = b.1 ∧ (⟨n - 1, Nat.sub_lt S.hn zero_lt_one⟩ : Fin n) ∈ a.2.1 ∧
            a.2.1.erase ⟨n - 1, Nat.sub_lt S.hn zero_lt_one⟩ = b.2.1) := by
          rintro ⟨_, hm, _⟩; exact hmem hm
        simp [chartS1, S.hn, hnot]
      rw [hlhs0, hrhs0, mul_zero, mul_zero]
  have htan_part : koszulSign p * ∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 *
      (∑ i : Fin (2 * n - 1), sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y *
        chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y) =
      ∑ i : Fin (2 * n - 1), (chartD1Tan S sys i y).mulVec
        (fun b => chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y) a := by
    have hsw1 : koszulSign p * ∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 *
        (∑ i : Fin (2 * n - 1), sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y *
          chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y) =
        ∑ i : Fin (2 * n - 1), ∑ j ∈ a.2.1.attach,
          (koszulSign p * wedgeSign a.2.1 j.1 * sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y) *
            chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsw1]
    refine Finset.sum_congr rfl fun i _ => ?_
    change _ = ∑ b : FormIdx n p q, chartD1Tan S sys i y a b *
      chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y
    simp only [chartD1Tan]
    have hb_term : ∀ b : FormIdx n p q,
        (if a.1 = b.1 then
          ∑ j ∈ a.2.1.attach,
            if a.2.1.erase j.1 = b.2.1 then
              koszulSign p * wedgeSign a.2.1 j.1 * sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y
            else 0
        else 0) * chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y =
        ∑ j ∈ a.2.1.attach,
          if a.1 = b.1 ∧ a.2.1.erase j.1 = b.2.1 then
            (koszulSign p * wedgeSign a.2.1 j.1 * sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y) *
              chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y
          else 0 := by
      intro b
      by_cases h1 : a.1 = b.1
      · simp only [h1, true_and, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h2 : a.2.1.erase j.1 = b.2.1 <;> simp [h2]
      · simp [h1]
    simp_rw [hb_term]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single (a.1, a.2.erase j.1 j.2)]
    · simp
    · intro b _ hb_ne
      have hnot : ¬ (a.1 = b.1 ∧ a.2.1.erase j.1 = b.2.1) := by
        rintro ⟨h1, h2⟩
        apply hb_ne; ext : 1; exact h1.symm; exact Subtype.ext h2.symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hzero_part : sys.coeffIJ (fun z' => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
      sys.coeffIJ u I J z' •
        S.dbar (sys.ofCoeff (PQForm.ofCoeff fun I' J' _ => if I' = I ∧ J' = J then 1 else 0)) z') a.1 a.2 z =
      (chartD1Zero S sys y).mulVec (fun b => C83.W9.tildeCoeff sys u b.1 b.2 y) a := by
    have frameCoeff_sum : ∀ {ι : Type} (L : Fin n → Cn n) (s : Finset ι)
        (f : ι → FormFiber n p (q + 1)),
        C87.frameCoeff L (∑ x ∈ s, f x) = ∑ x ∈ s, C87.frameCoeff L (f x) := by
      intro ι L s f
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, C87.frameCoeff_add, ih]
    have hcoeff_sum : ∀ w ∈ O ∩ S.Ω,
        sys.coeffIJ (fun z' => ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
          sys.coeffIJ u I J z' • S.dbar (basisForm S sys I J) z') a.1 a.2 w =
        ∑ I : MultiIdx n p, ∑ J : MultiIdx n q, sys.coeffIJ u I J w *
          sys.coeffIJ (S.dbar (basisForm S sys I J)) a.1 a.2 w := by
      intro w _
      simp only [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
      change (C87.frameCoeff (fun a => sys.L a w) (∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        sys.coeffIJ u I J w • S.dbar (basisForm S sys I J) w)).coeff a.1 a.2 = _
      rw [frameCoeff_sum (fun a => sys.L a w) Finset.univ]
      simp_rw [frameCoeff_sum (fun a => sys.L a w) Finset.univ, C87.frameCoeff_smul]
      simp [FormFiber.coeff, C87.formFrameCoeff, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
    dsimp only [basisForm] at hcoeff_sum
    rw [hcoeff_sum z hz_mem]
    change _ = ∑ b : FormIdx n p q, chartD1Zero S sys y a b * C83.W9.tildeCoeff sys u b.1 b.2 y
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
    have hdbar_eq : S.dbar (basisForm S sys I J) z = C87.dbarCoord (basisForm S sys I J) z :=
      S.dbar_eq_dbarCoord_of_mem_open (basisForm S sys I J) hz_mem.2
    have hco_eq : sys.coeffIJ (S.dbar (basisForm S sys I J)) a.1 a.2 z =
        sys.coeffIJ (C87.dbarCoord (basisForm S sys I J)) a.1 a.2 (sys.Ψinv y) := by
      simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff, z, hdbar_eq]
    have hu_eq : sys.coeffIJ u I J z = C83.W9.tildeCoeff sys u I J y := by
      simp only [C83.W9.tildeCoeff, hy_Uc, hy_neg.le, and_self, ↓reduceIte, z]
    dsimp only [basisForm] at hco_eq
    rw [hco_eq, hu_eq, mul_comm]; rfl
  have hexpand : koszulSign p * ∑ j ∈ a.2.1.attach,
      wedgeSign a.2.1 j.1 * (sys.L j.1).applyBar (sys.coeffIJ u a.1 (a.2.erase j.1 j.2)) z =
      (sys.aFn y : ℂ) * ((chartS1 n p q).mulVec
        (fun b => chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y)) a +
      ∑ i : Fin (2 * n - 1), (chartD1Tan S sys i y).mulVec
        (fun b => chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u b.1 b.2 y') y) a := by
    simp_rw [hLbar_eq, hsplit]
    have hd : (∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 *
        ((∑ i : Fin (2 * n - 1), sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y *
            chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y) +
          sys.bCoeff j.1 (C87.chartNormalIdx S.hn) y *
            chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y)) =
        (∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 *
          (∑ i : Fin (2 * n - 1), sys.bCoeff j.1 ⟨i.1, by have := i.isLt; omega⟩ y *
            chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y)) +
        (∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 *
          (sys.bCoeff j.1 (C87.chartNormalIdx S.hn) y *
            chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 (a.2.erase j.1 j.2) y') y)) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hd, mul_add, add_comm (koszulSign p * ∑ j ∈ a.2.1.attach, wedgeSign a.2.1 j.1 * _),
      hnorm_part, htan_part]
  rw [hexpand, hzero_part]

private lemma evalChartD1_eq_tildeCoeff_dbar {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq : q ≤ n)
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω)) (a : FormIdx n p (q + 1)) :
    C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y =
      evalChartD1 S sys (chartData S sys p q) (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y :=
  evalChartD1_eq_tildeCoeff_dbar_on S sys hp hq sys.isOpen_Uc Set.Subset.rfl
    (C83.W9.SmoothUpToBoundaryW9.mono_open hu (Set.subset_univ _)) hy a

private lemma cnToChartCLE_norm_sq {n : ℕ} (hn : 1 ≤ n) (v : Cn n) :
    ‖(C87.cnToChartCLE hn v).1‖ ^ 2 + ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = ‖v‖ ^ 2 := by
  let R := Catlin.Standard.FourierSobolev.W9KohnNirenberg.cnRealEquiv n
  let g : ℕ → ℝ := fun k => if h : k < 2 * n then (R v ⟨k, h⟩) ^ 2 else 0
  have hR : ‖v‖ ^ 2 = ∑ k ∈ Finset.range (2 * n), g k := by
    rw [← R.norm_map v, EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [g, k.isLt, Real.norm_eq_abs, sq_abs]
  have h1 : ‖(C87.cnToChartCLE hn v).1‖ ^ 2 = ∑ k ∈ Finset.range (2 * n - 1), g k := by
    rw [EuclideanSpace.norm_sq_eq, ← Fin.sum_univ_eq_sum_range g]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hα : (α : ℕ) < 2 * n := by omega
    simp only [g, hα, dite_true, Real.norm_eq_abs, sq_abs]
    rfl
  have h2 : ‖(C87.cnToChartCLE hn v).2‖ ^ 2 = g (2 * n - 1) := by
    have hlt : 2 * n - 1 < 2 * n := by omega
    have hm : (2 * n - 1) % 2 ≠ 0 := by omega
    have hk : (⟨(2 * n - 1) / 2, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    simp only [g, hlt, dite_true, Real.norm_eq_abs, sq_abs]
    show ((v ⟨n - 1, by omega⟩).im) ^ 2 = _
    simp [R, Catlin.Standard.FourierSobolev.W9KohnNirenberg.cnRealEquiv, hm, hk]
  have hrange : Finset.range (2 * n) = Finset.range (2 * n - 1 + 1) := by
    congr 1; omega
  rw [hR, h1, h2, hrange, Finset.sum_range_succ]

private lemma cnToChartCLE_measurePreserving {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.MeasurePreserving (C87.cnToChartCLE hn) MeasureTheory.volume MeasureTheory.volume :=
  Catlin.Standard.Calculus.ChangeOfVariables.measurePreserving_prod_of_norm_sq
    (C87.cnToChartCLE hn) (cnToChartCLE_norm_sq hn)

private lemma dzbar_conj {n : ℕ} (k : Fin n) (f : Cn n → ℂ) {z : Cn n}
    (hf : DifferentiableAt ℝ f z) :
    dzbar k (fun w => conj (f w)) z = conj (dz k f z) := by
  have hcomp := fderiv_comp z Complex.conjCLE.differentiableAt hf
  rw [Complex.conjCLE.fderiv] at hcomp
  change (1 / 2 : ℂ) * (fderiv ℝ (Complex.conjCLE ∘ f) z (Cn.e k) +
      Complex.I * fderiv ℝ (Complex.conjCLE ∘ f) z (Complex.I • Cn.e k)) =
    conj ((1 / 2 : ℂ) * (fderiv ℝ f z (Cn.e k) - Complex.I * fderiv ℝ f z (Complex.I • Cn.e k)))
  rw [hcomp]
  change (1 / 2 : ℂ) * (conj (fderiv ℝ f z (Cn.e k)) +
      Complex.I * conj (fderiv ℝ f z (Complex.I • Cn.e k))) =
    conj ((1 / 2 : ℂ) * (fderiv ℝ f z (Cn.e k) - Complex.I * fderiv ℝ f z (Complex.I • Cn.e k)))
  have hhalf : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simpa using Complex.conj_ofReal (1 / 2 : ℝ)
  rw [map_mul, hhalf, map_sub, map_mul, Complex.conj_I]
  ring

private lemma sum_erase_wedgeSign_eq_prependBar {n p r : ℕ} (I : MultiIdx n p)
    (f : Fin n → MultiIdx n r → ℂ) (c : FormFiber n p (r + 1)) :
    ∑ J : MultiIdx n (r + 1),
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * f k.1 (J.erase k.1 k.2)) * conj (FormFiber.coeff c I J) =
    ∑ K : MultiIdx n r, ∑ k : Fin n, f k K * conj (FormFiber.prependBar c I k K) := by
  have h1 : ∀ J : MultiIdx n (r + 1),
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * f k.1 (J.erase k.1 k.2)) * conj (FormFiber.coeff c I J) =
      ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * f k.1 (J.erase k.1 k.2) * conj (FormFiber.coeff c I J) := by
    intro J; rw [Finset.sum_mul]
  simp_rw [h1]
  have hL : (∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
      wedgeSign J.1 k.1 * f k.1 (J.erase k.1 k.2) * conj (FormFiber.coeff c I J)) =
      ∑ p' ∈ Finset.univ.sigma (fun J : MultiIdx n (r + 1) => J.1.attach),
        wedgeSign p'.1.1 p'.2.1 * f p'.2.1 (p'.1.erase p'.2.1 p'.2.2) * conj (FormFiber.coeff c I p'.1) :=
    (Finset.sum_sigma Finset.univ (fun J : MultiIdx n (r + 1) => J.1.attach)
      (fun p' => wedgeSign p'.1.1 p'.2.1 * f p'.2.1 (p'.1.erase p'.2.1 p'.2.2) * conj (FormFiber.coeff c I p'.1))).symm
  have hR : (∑ K : MultiIdx n r, ∑ k : Fin n, f k K * conj (FormFiber.prependBar c I k K)) =
      ∑ q' ∈ Finset.univ.sigma (fun K : MultiIdx n r => Finset.univ.filter (fun k : Fin n => k ∉ K.1)),
        f q'.2 q'.1 * conj (FormFiber.prependBar c I q'.2 q'.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k ∉ K.1)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun k : Fin n => ¬ k ∉ K.1),
        f x K * conj (FormFiber.prependBar c I x K) = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hx_mem : x ∈ K.1 := by simpa using (Finset.mem_filter.mp hx).2
      rw [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_mem _ hx_mem, map_zero, mul_zero]
    rw [h0, add_zero]
  rw [hL, hR]
  refine Finset.sum_bij'
    (fun p' _ => ⟨p'.1.erase p'.2.1 p'.2.2, p'.2.1⟩)
    (fun q' hq => ⟨MultiIdx.insert q'.2 q'.1 (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2,
      ⟨q'.2, MultiIdx.mem_insert_self _ _ _⟩⟩)
    (fun p' _ => ?_) (fun _ _ => ?_) (fun p' _ => ?_) (fun q' hq => ?_) (fun p' _ => ?_)
  · refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    exact Finset.notMem_erase p'.2.1 p'.1.1
  · exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩
  · rcases p' with ⟨J, ⟨k, hk⟩⟩
    have hJ : MultiIdx.insert k (J.erase k hk) (Finset.notMem_erase k J.1) = J :=
      Subtype.ext (Finset.insert_erase hk)
    refine Sigma.ext hJ ?_
    exact (Subtype.heq_iff_coe_eq (fun x => by
      change x ∈ (MultiIdx.insert k (J.erase k hk) (Finset.notMem_erase k J.1)).1 ↔ x ∈ J.1
      rw [hJ])).mpr rfl
  · rcases q' with ⟨K, k⟩
    have hk : k ∉ K.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
    ext1
    · exact Subtype.ext (Finset.erase_insert hk)
    · rfl
  · rcases p' with ⟨J, ⟨k, hk⟩⟩
    have hnot : k ∉ (J.erase k hk).1 := Finset.notMem_erase k J.1
    rw [FormFiber.prependBar, prependCoeff_succ, formCoeffExt_of_notMem _ hnot]
    have hins : MultiIdx.insert k (J.erase k hk) hnot = J := Subtype.ext (Finset.insert_erase hk)
    have hw : wedgeSign (J.erase k hk).1 k = wedgeSign J.1 k := by simp [wedgeSign]
    have hconj_w : conj (wedgeSign J.1 k) = wedgeSign J.1 k := by
      simp [wedgeSign, CConvexGromov.wedgeSign]
    rw [hins, hw, map_mul, hconj_w]
    ring

private lemma contDiffOn_prependBar {n p r : ℕ} {O : Set (Cn n)}
    {F : PQForm n p (r + 1)} (hF : ContDiffOn ℝ ∞ F O)
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n r) :
    ContDiffOn ℝ ∞ (PQForm.prependBar F I k K) O := by
  by_cases hk : k ∈ K.1
  · have h0 : PQForm.prependBar F I k K = 0 := funext fun w => by
      dsimp [PQForm.prependBar, FormFiber.prependBar]
      rw [prependCoeff_succ, formCoeffExt_of_mem _ hk]
    rw [h0]; exact contDiffOn_const
  · have heq : PQForm.prependBar F I k K = fun w =>
        wedgeSign (MultiIdx.insert k K hk).1 k *
          FormFiber.coeff (F w) I (MultiIdx.insert k K hk) := funext fun w => by
      dsimp [PQForm.prependBar, FormFiber.prependBar]
      rw [prependCoeff_succ, formCoeffExt_of_notMem _ hk]
      simp [wedgeSign, FormFiber.coeff]
    rw [heq]
    exact contDiffOn_const.mul ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hF (I, MultiIdx.insert k K hk))

private lemma integrableOn_coeff_dzbar_mul_conj {n : ℕ} {O : Set (Cn n)} (hO : IsOpen O)
    {f t : Cn n → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (hf_ts : tsupport f ⊆ O) (ht_cd : ContDiffOn ℝ ∞ t O) (k : Fin n) (c : ℂ) :
    MeasureTheory.IntegrableOn (fun z => c * dzbar k f z * conj (t z)) O := by
  classical
  have ht_conj : ContDiffOn ℝ ∞ (fun z => conj (t z)) O :=
    Complex.conjCLE.contDiff.comp_contDiffOn ht_cd
  have hfn_c : Continuous (fun z => if z ∈ O then c * dzbar k f z * conj (t z) else 0) := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z ∈ O
    · have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) O :=
        hf_cd.contDiffOn.fderiv_of_isOpen hO (m := ∞) (by simp)
      have hdz_cd : ContDiffOn ℝ ∞ (dzbar k f) O :=
        contDiffOn_const.mul ((hfd.clm_apply contDiffOn_const).add
          (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
      have hc : ContinuousOn (fun w => c * dzbar k f w * conj (t w)) O :=
        ((contDiffOn_const.mul hdz_cd).mul ht_conj).continuousOn
      exact (hc.continuousAt (hO.mem_nhds hz)).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨O, hO.mem_nhds hz, fun w hw => by simp [hw]⟩)
    · have hnot : z ∉ tsupport f := fun hm => hz (hf_ts hm)
      have hloc : (fun w => if w ∈ O then c * dzbar k f w * conj (t w) else 0) =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport (f := f)).isOpen_compl.mem_nhds hnot] with y hy
        have hl : f =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hy
        by_cases hyO : y ∈ O <;> simp [hyO, dzbar, dzbarDir, hl.fderiv_eq]
      exact continuousAt_const.congr hloc.symm
  have hcs : HasCompactSupport (fun z => if z ∈ O then c * dzbar k f z * conj (t z) else 0) :=
    HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun z hz => by
      by_contra hnot
      have hl : f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      apply hz; by_cases hzO : z ∈ O <;> simp [hzO, dzbar, dzbarDir, hl.fderiv_eq]
  exact (hfn_c.integrable_of_hasCompactSupport hcs).integrableOn.congr_fun
    (fun z hz => by simp [hz]) hO.measurableSet

private lemma integrableOn_coeff_mul_conj_dz {n : ℕ} {O : Set (Cn n)} (hO : IsOpen O)
    {f F : Cn n → ℂ} (hf_cd : ContDiff ℝ ∞ f) (hf_cs : HasCompactSupport f)
    (hf_ts : tsupport f ⊆ O) (hF_cd : ContDiffOn ℝ ∞ F O) (k : Fin n) :
    MeasureTheory.IntegrableOn (fun z => f z * conj (dz k F z)) O := by
  classical
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ F) O := hF_cd.fderiv_of_isOpen hO (m := ∞) (by simp)
  have hdz_cd : ContDiffOn ℝ ∞ (fun z => conj (dz k F z)) O := by
    have he1 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z (Cn.e k)) O := hfd.clm_apply contDiffOn_const
    have he2 : ContDiffOn ℝ ∞ (fun z => fderiv ℝ F z (Complex.I • Cn.e k)) O :=
      hfd.clm_apply contDiffOn_const
    have hcd_dz : ContDiffOn ℝ ∞ (dz k F) O := by
      change ContDiffOn ℝ ∞ (fun z => (1 / 2 : ℂ) *
        (fderiv ℝ F z (Cn.e k) - Complex.I * fderiv ℝ F z (Complex.I • Cn.e k))) O
      exact contDiffOn_const.mul (he1.sub (contDiffOn_const.mul he2))
    exact Complex.conjCLE.contDiff.comp_contDiffOn hcd_dz
  have hfn_c : Continuous (fun z => if z ∈ O then f z * conj (dz k F z) else 0) := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z ∈ O
    · have hc : ContinuousOn (fun w => f w * conj (dz k F w)) O :=
        (hf_cd.contDiffOn.mul hdz_cd).continuousOn
      exact (hc.continuousAt (hO.mem_nhds hz)).congr
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨O, hO.mem_nhds hz, fun w hw => by simp [hw]⟩)
    · have hnot : z ∉ tsupport f := fun hm => hz (hf_ts hm)
      have hloc : (fun w => if w ∈ O then f w * conj (dz k F w) else 0) =ᶠ[𝓝 z] 0 := by
        filter_upwards [(isClosed_tsupport (f := f)).isOpen_compl.mem_nhds hnot] with y hy
        have hy0 : f y = 0 := image_eq_zero_of_notMem_tsupport hy
        by_cases hyO : y ∈ O <;> simp [hyO, hy0]
      exact continuousAt_const.congr hloc.symm
  have hcs : HasCompactSupport (fun z => if z ∈ O then f z * conj (dz k F z) else 0) :=
    HasCompactSupport.of_support_subset_isCompact hf_cs.isCompact fun z hz => by
      by_contra hnot
      have hz0 : f z = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hz; by_cases hzO : z ∈ O <;> simp [hzO, hz0]
  exact (hfn_c.integrable_of_hasCompactSupport hcs).integrableOn.congr_fun
    (fun z hz => by simp [hz]) hO.measurableSet

private lemma interior_ibp {n p q : ℕ} (S : C83.W9.Setting n) (hq1 : 1 ≤ q)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u S.Ω)
    {v : PQForm n p (q - 1)} (hv_cd : ContDiff ℝ ∞ v) (hv_cs : HasCompactSupport v)
    (hv_ts : tsupport v ⊆ S.Ω) :
    S.l2Inner (S.dbarPred v) u = S.l2Inner v (S.vartheta u) := by
  classical
  cases q with
  | zero => omega
  | succ r =>
    rw [S.dbarPred_succ]
    let tH : PQForm n p (r + 1) := fun z => (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z)
    have htH_cd : ContDiffOn ℝ ∞ tH S.Ω := by
      have hκ : ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ)) S.Ω :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn (S.contDiffOn_kappa.mono S.sub_Nhd)
      have hsharp : ContDiffOn ℝ ∞ (fun z => C83.W9.metricSharp (S.G z) (u z)) S.Ω := by
        change ContDiffOn ℝ ∞ (fun z => C87.exteriorMap ((S.G z)⁻¹).transpose ((S.G z)⁻¹) (u z)) S.Ω
        exact contDiffOn_exteriorMap
          (fun i j => (S.contDiffOn_inv_G j i).mono S.sub_Nhd)
          (fun i j => (S.contDiffOn_inv_G i j).mono S.sub_Nhd) hu
      exact hκ.smul hsharp
    have hset_L : S.l2Inner (S.dbar v) u =
        ∫ z in S.Ω, ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
          (koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z) *
            conj (FormFiber.coeff (tH z) I J) := by
      have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (MeasureTheory.volume.restrict S.Ω) :=
        ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
      have hκ_top : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < ⊤ :=
        Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [C83.W9.Setting.l2Inner, C83.W9.Setting.dVg,
        setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_aem hκ_top _ S.isOpen_Ω.measurableSet]
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      rw [ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le, Complex.real_smul,
        C83.W9.Setting.fiberInner, C83.W9.fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (S.sub_Nhd hz)),
        S.dbar_eq_dbarCoord_of_mem_open v hz]
      have hsc : (S.kappa z : ℂ) * C87.orthoInner (C87.dbarCoord v z) (C83.W9.metricSharp (S.G z) (u z)) =
          C87.orthoInner (C87.dbarCoord v z) (tH z) := by
        simp only [C87.orthoInner, tH, FormFiber.coeff_smul, map_mul, Complex.conj_ofReal, Finset.mul_sum]
        refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
        ring
      rw [hsc]
      rfl
    have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (MeasureTheory.volume.restrict S.Ω) :=
      ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
    have hκ_top : ∀ᵐ z ∂(MeasureTheory.volume.restrict S.Ω), ENNReal.ofReal (S.kappa z) < ⊤ :=
      Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    have hibp_scalar : ∀ (I : MultiIdx n p) (J : MultiIdx n (r + 1)) (k : Fin n) (hk : k ∈ J.1),
        (∫ z in S.Ω, wedgeSign J.1 k * dzbar k (PQForm.coeff v I (J.erase k hk)) z *
            conj (FormFiber.coeff (tH z) I J)) =
          -(wedgeSign J.1 k * ∫ z in S.Ω, PQForm.coeff v I (J.erase k hk) z *
            conj (dz k (fun w => FormFiber.coeff (tH w) I J) z)) := by
      intro I J k hk
      let f : Cn n → ℂ := PQForm.coeff v I (J.erase k hk)
      let g : Cn n → ℂ := fun w => if w ∈ S.Ω then conj (FormFiber.coeff (tH w) I J) else 0
      have hf_cd : ContDiff ℝ ∞ f :=
        ((EuclideanSpace.proj (I, J.erase k hk) : FormFiber n p r →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv_cd
      have hf_ts : tsupport f ⊆ S.Ω :=
        (closure_mono fun z (hz : f z ≠ 0) => show v z ≠ 0 from fun h0 => hz (by simp [f, h0])).trans hv_ts
      have hg_cd : ContDiffOn ℝ ∞ g S.Ω := by
        have ht := Complex.conjCLE.contDiff.comp_contDiffOn ((contDiffOn_piLp (𝕜 := ℝ) 2).mp htH_cd (I, J))
        exact ht.congr fun w hw => by simp [g, hw]
      have hfg_cd : ContDiff ℝ 1 (fun w => f w * g w) := by
        rw [contDiff_iff_contDiffAt]
        intro w
        by_cases hw : w ∈ S.Ω
        · exact ((hf_cd.contDiffOn.mul hg_cd).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
            (S.isOpen_Ω.mem_nhds hw)
        · have hnot : w ∉ tsupport f := fun hm => hw (hf_ts hm)
          have hloc : (fun z => f z * g z) =ᶠ[𝓝 w] 0 := by
            filter_upwards [(isClosed_tsupport (f := f)).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact contDiffAt_const.congr_of_eventuallyEq hloc
      have hf_cs : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun z (hz : f z ≠ 0) =>
          subset_closure (show v z ≠ 0 from fun h0 => hz (by simp [f, h0]))
      have hfg_cs : HasCompactSupport (fun w => f w * g w) := hf_cs.mul_right
      have h0e := CConvexGromov.integral_fderiv_eq_zero hfg_cd hfg_cs (Cn.e k)
      have h0i := CConvexGromov.integral_fderiv_eq_zero hfg_cd hfg_cs (Complex.I • Cn.e k)
      have hdzbar0 : (∫ w : Cn n, dzbar k (fun z => f z * g z) w) = 0 := by
        have heq : (fun w : Cn n => dzbar k (fun z => f z * g z) w) =
            fun w => (1 / 2 : ℂ) * (fderiv ℝ (fun z => f z * g z) w (Cn.e k) +
              Complex.I * fderiv ℝ (fun z => f z * g z) w (Complex.I • Cn.e k)) := rfl
        rw [heq, MeasureTheory.integral_const_mul, MeasureTheory.integral_add]
        · rw [MeasureTheory.integral_const_mul, h0e, h0i, mul_zero, add_zero, mul_zero]
        · exact ((hfg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
            (hfg_cs.fderiv_apply ℝ _)
        · exact (continuous_const.mul ((hfg_cd.continuous_fderiv one_ne_zero).clm_apply
            continuous_const)).integrable_of_hasCompactSupport
            ((hfg_cs.fderiv_apply ℝ (Complex.I • Cn.e k)).mul_left)
      have hg_diff : ∀ z ∈ S.Ω, DifferentiableAt ℝ g z := fun z hz =>
        (hg_cd.differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hz)
      have hleib : ∀ z ∈ S.Ω, dzbar k (fun w => f w * g w) z =
          dzbar k f z * g z + f z * dzbar k g z := by
        intro z hz
        have hfd := fderiv_mul (hf_cd.differentiable (by simp) z) (hg_diff z hz)
        change fderiv ℝ (fun w => f w * g w) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z at hfd
        have he1 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Cn.e k)) hfd
        have he2 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Complex.I • Cn.e k)) hfd
        simp only [dzbar, dzbarDir, add_apply, smul_apply, smul_eq_mul] at he1 he2 ⊢
        rw [he1, he2]; ring
      have hset0 : (∫ z in S.Ω, dzbar k (fun w => f w * g w) z) = 0 := by
        have hcompl : ∀ z ∉ S.Ω, dzbar k (fun w => f w * g w) z = 0 := by
          intro z hz
          have hnot : z ∉ tsupport f := fun hm => hz (hf_ts hm)
          have hloc : (fun w => f w * g w) =ᶠ[𝓝 z] 0 := by
            filter_upwards [(isClosed_tsupport (f := f)).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          simp [dzbar, dzbarDir, hloc.fderiv_eq]
        rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, hdzbar0]
      have hcongr_g : ∀ z ∈ S.Ω, g z = conj (FormFiber.coeff (tH z) I J) := fun z hz => by simp [g, hz]
      have hcongr_dz : ∀ z ∈ S.Ω, dzbar k g z = conj (dz k (fun w => FormFiber.coeff (tH w) I J) z) := by
        intro z hz
        have hev : g =ᶠ[𝓝 z] fun w => conj (FormFiber.coeff (tH w) I J) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨S.Ω, S.isOpen_Ω.mem_nhds hz, hcongr_g⟩
        have hd_tH : DifferentiableAt ℝ (fun w => FormFiber.coeff (tH w) I J) z :=
          (((contDiffOn_piLp (𝕜 := ℝ) 2).mp htH_cd (I, J)).differentiableOn
            (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hz)
        rw [dzbar, dzbarDir, hev.fderiv_eq, ← dzbarDir, ← dzbar]
        exact dzbar_conj k (fun w => FormFiber.coeff (tH w) I J) hd_tH
      have hint_fg : MeasureTheory.IntegrableOn (fun z => dzbar k f z * g z) S.Ω := by
        have h1 := integrableOn_coeff_dzbar_mul_conj S.isOpen_Ω hf_cd hf_cs hf_ts
          ((contDiffOn_piLp (𝕜 := ℝ) 2).mp htH_cd (I, J)) k 1
        refine h1.congr_fun (fun z hz => by simp [hcongr_g z hz]) S.isOpen_Ω.measurableSet
      have hint_fdg : MeasureTheory.IntegrableOn (fun z => f z * dzbar k g z) S.Ω := by
        have heq_f : Set.EqOn (fun z => f z * dzbar k g z)
            (fun z => dzbar k (fun w => f w * g w) z - dzbar k f z * g z) S.Ω := fun z hz => by
          dsimp only; rw [hleib z hz]; ring
        have hint_tot : MeasureTheory.IntegrableOn (fun z => dzbar k (fun w => f w * g w) z) S.Ω := by
          have hcT : Continuous (fun z => dzbar k (fun w => f w * g w) z) :=
            (((hfg_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const |>.add
              (continuous_const.mul ((hfg_cd.continuous_fderiv one_ne_zero).clm_apply
                continuous_const))).const_mul _)
          have hcsT : HasCompactSupport (fun z => dzbar k (fun w => f w * g w) z) :=
            HasCompactSupport.of_support_subset_isCompact hfg_cs.isCompact fun z hz => by
              by_contra hnot
              have hl : (fun w => f w * g w) =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
              apply hz; simp [dzbar, dzbarDir, hl.fderiv_eq]
          exact (hcT.integrable_of_hasCompactSupport hcsT).integrableOn
        exact (hint_tot.sub hint_fg).congr_fun heq_f.symm S.isOpen_Ω.measurableSet
      have hadd : (∫ z in S.Ω, dzbar k f z * g z) + (∫ z in S.Ω, f z * dzbar k g z) = 0 := by
        rw [← MeasureTheory.integral_add hint_fg hint_fdg]
        have hce : (∫ z in S.Ω, dzbar k f z * g z + f z * dzbar k g z) =
            ∫ z in S.Ω, dzbar k (fun w => f w * g w) z :=
          MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => (hleib z hz).symm
        rw [hce, hset0]
      have hneg := eq_neg_of_add_eq_zero_left hadd
      have hA : (∫ z in S.Ω, dzbar k f z * conj (FormFiber.coeff (tH z) I J)) =
          ∫ z in S.Ω, dzbar k f z * g z :=
        MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => by rw [hcongr_g z hz]
      have hB : (∫ z in S.Ω, f z * conj (dz k (fun w => FormFiber.coeff (tH w) I J) z)) =
          ∫ z in S.Ω, f z * dzbar k g z :=
        MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => by rw [hcongr_dz z hz]
      rw [show (fun z => wedgeSign J.1 k * dzbar k f z * conj (FormFiber.coeff (tH z) I J)) =
          fun z => wedgeSign J.1 k * (dzbar k f z * conj (FormFiber.coeff (tH z) I J)) from
          funext fun z => by ring,
        MeasureTheory.integral_const_mul, hA, hneg, hB, mul_neg]
    -- Complete the double-sum algebra and identify with `S.l2Inner v (S.vartheta u)`
    have hset_R : S.l2Inner v (S.vartheta u) =
        ∫ z in S.Ω, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
          PQForm.coeff v I K z *
            conj (-koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z) := by
      rw [C83.W9.Setting.l2Inner, C83.W9.Setting.dVg,
        setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hκ_aem hκ_top _ S.isOpen_Ω.measurableSet]
      refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
      rw [ENNReal.toReal_ofReal (S.kappa_pos (S.sub_Nhd hz)).le, Complex.real_smul,
        C83.W9.Setting.fiberInner]
      let F : FormFiber n p r := FormFiber.ofCoeff fun I K =>
        -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z
      have hv_eq : S.vartheta u z = ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) F := by
        change ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z)
          (FormFiber.ofCoeff fun I K => -koszulSign p * ∑ k : Fin n,
            C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z) = _
        congr 2; apply FormFiber.ext; intro I K; simp only [F, FormFiber.coeff_ofCoeff]; congr 1
        refine Finset.sum_congr rfl fun k _ => C83.W9.dzLim_eq_of_mem_open S.isOpen_Ω k _ hz
      rw [hv_eq, C87.fiberMetricInner_symm (S.isHermitian_G (S.sub_Nhd hz)),
        C87.fiberMetricInner_smul_left, map_mul, map_inv₀, Complex.conj_ofReal,
        ← C87.fiberMetricInner_symm (S.isHermitian_G (S.sub_Nhd hz)),
        C83.W9.fiberMetricInner_eq_orthoInner_metricSharp (S.isHermitian_G (S.sub_Nhd hz)),
        C83.W9.metricSharp_metricFlat (S.isUnit_det_G (S.sub_Nhd hz))]
      have hκ_ne : (S.kappa z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.sub_Nhd hz)).ne'
      rw [show (S.kappa z : ℂ) * ((S.kappa z : ℂ)⁻¹ * C87.orthoInner (v z) F) =
          C87.orthoInner (v z) F by field_simp [hκ_ne]]
      rfl
    rw [hset_L, hset_R]
    -- Swap integral and finite sums using compact support of `v`
    have hint_L : ∀ (I : MultiIdx n p) (J : MultiIdx n (r + 1)) (k : Fin n) (hk : k ∈ J.1),
        MeasureTheory.IntegrableOn (fun z => wedgeSign J.1 k *
          dzbar k (PQForm.coeff v I (J.erase k hk)) z * conj (FormFiber.coeff (tH z) I J)) S.Ω := by
      intro I J k hk
      let f : Cn n → ℂ := PQForm.coeff v I (J.erase k hk)
      have hf_cd : ContDiff ℝ ∞ f :=
        ((EuclideanSpace.proj (I, J.erase k hk) : FormFiber n p r →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv_cd
      have hf_ts : tsupport f ⊆ S.Ω :=
        (closure_mono fun z (hz : f z ≠ 0) => show v z ≠ 0 from fun h0 => hz (by simp [f, h0])).trans hv_ts
      have hf_cs : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun z (hz : f z ≠ 0) =>
          subset_closure (show v z ≠ 0 from fun h0 => hz (by simp [f, h0]))
      exact integrableOn_coeff_dzbar_mul_conj S.isOpen_Ω hf_cd hf_cs hf_ts
        ((contDiffOn_piLp (𝕜 := ℝ) 2).mp htH_cd (I, J)) k (wedgeSign J.1 k)
    have hint_R : ∀ (I : MultiIdx n p) (K : MultiIdx n r) (k : Fin n),
        MeasureTheory.IntegrableOn (fun z => PQForm.coeff v I K z *
          conj (dz k (PQForm.prependBar tH I k K) z)) S.Ω := by
      intro I K k
      let f : Cn n → ℂ := PQForm.coeff v I K
      have hf_cd : ContDiff ℝ ∞ f :=
        ((EuclideanSpace.proj (I, K) : FormFiber n p r →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hv_cd
      have hf_ts : tsupport f ⊆ S.Ω :=
        (closure_mono fun z (hz : f z ≠ 0) => show v z ≠ 0 from fun h0 => hz (by simp [f, h0])).trans hv_ts
      have hf_cs : HasCompactSupport f :=
        HasCompactSupport.of_support_subset_isCompact hv_cs.isCompact fun z (hz : f z ≠ 0) =>
          subset_closure (show v z ≠ 0 from fun h0 => hz (by simp [f, h0]))
      exact integrableOn_coeff_mul_conj_dz S.isOpen_Ω hf_cd hf_cs hf_ts
        (contDiffOn_prependBar htH_cd I k K) k
    have hint_LJ : ∀ (I : MultiIdx n p) (J : MultiIdx n (r + 1)),
        MeasureTheory.IntegrableOn (fun z => (koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z) *
          conj (FormFiber.coeff (tH z) I J)) S.Ω := by
      intro I J
      have heq : (fun z => (koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z) *
            conj (FormFiber.coeff (tH z) I J)) =
          fun z => koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z *
              conj (FormFiber.coeff (tH z) I J) := by
        funext z; rw [mul_assoc, Finset.sum_mul]
      rw [heq]
      exact (MeasureTheory.integrable_finsetSum J.1.attach fun k _ => hint_L I J k.1 k.2).const_mul _
    have hconj_k : conj (koszulSign p) = koszulSign p := by simp [koszulSign]
    have hint_RK : ∀ (I : MultiIdx n p) (K : MultiIdx n r),
        MeasureTheory.IntegrableOn (fun z => PQForm.coeff v I K z *
          conj (-koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z)) S.Ω := by
      intro I K
      have heq : (fun z => PQForm.coeff v I K z *
            conj (-koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z)) =
          fun z => (-koszulSign p) * ∑ k : Fin n,
            PQForm.coeff v I K z * conj (dz k (PQForm.prependBar tH I k K) z) := by
        funext z
        simp only [map_mul, map_neg, hconj_k, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [heq]
      exact (MeasureTheory.integrable_finsetSum Finset.univ fun k _ => hint_R I K k).const_mul _
    have hL_sum : (∫ z in S.Ω, ∑ I : MultiIdx n p, ∑ J : MultiIdx n (r + 1),
        (koszulSign p * ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z) *
          conj (FormFiber.coeff (tH z) I J)) =
        ∑ I : MultiIdx n p, (-koszulSign p) * ∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
          wedgeSign J.1 k.1 * ∫ z in S.Ω, PQForm.coeff v I (J.erase k.1 k.2) z *
            conj (dz k.1 (fun w => FormFiber.coeff (tH w) I J) z) := by
      rw [MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun J _ => hint_LJ I J]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun J _ => hint_LJ I J]
      have hterm : ∀ J : MultiIdx n (r + 1),
          (∫ z in S.Ω, (koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z) *
            conj (FormFiber.coeff (tH z) I J)) =
          (-koszulSign p) * ∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
            ∫ z in S.Ω, PQForm.coeff v I (J.erase k.1 k.2) z *
              conj (dz k.1 (fun w => FormFiber.coeff (tH w) I J) z) := by
        intro J
        have heq : (fun z => (koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z) *
              conj (FormFiber.coeff (tH z) I J)) =
            fun z => koszulSign p * ∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z *
                conj (FormFiber.coeff (tH z) I J) := by
          funext z; rw [mul_assoc, Finset.sum_mul]
        rw [heq, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum J.1.attach fun k _ => hint_L I J k.1 k.2]
        have hsum_k : (∑ k ∈ J.1.attach, ∫ z in S.Ω,
            wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff v I (J.erase k.1 k.2)) z *
              conj (FormFiber.coeff (tH z) I J)) =
            -(∑ k ∈ J.1.attach, wedgeSign J.1 k.1 * ∫ z in S.Ω,
              PQForm.coeff v I (J.erase k.1 k.2) z *
                conj (dz k.1 (fun w => FormFiber.coeff (tH w) I J) z)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun k _ => hibp_scalar I J k.1 k.2
        rw [hsum_k, mul_neg, neg_mul]
      simp_rw [hterm, ← Finset.mul_sum]
    have hR_sum : (∫ z in S.Ω, ∑ I : MultiIdx n p, ∑ K : MultiIdx n r,
        PQForm.coeff v I K z *
          conj (-koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z)) =
        ∑ I : MultiIdx n p, (-koszulSign p) * ∑ K : MultiIdx n r, ∑ k : Fin n,
          ∫ z in S.Ω, PQForm.coeff v I K z * conj (dz k (PQForm.prependBar tH I k K) z) := by
      rw [MeasureTheory.integral_finsetSum Finset.univ fun I _ =>
        MeasureTheory.integrable_finsetSum Finset.univ fun K _ => hint_RK I K]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [MeasureTheory.integral_finsetSum Finset.univ fun K _ => hint_RK I K]
      have hterm : ∀ K : MultiIdx n r,
          (∫ z in S.Ω, PQForm.coeff v I K z *
            conj (-koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z)) =
          (-koszulSign p) * ∑ k : Fin n,
            ∫ z in S.Ω, PQForm.coeff v I K z * conj (dz k (PQForm.prependBar tH I k K) z) := by
        intro K
        have heq : (fun z => PQForm.coeff v I K z *
              conj (-koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z)) =
            fun z => (-koszulSign p) * ∑ k : Fin n,
              PQForm.coeff v I K z * conj (dz k (PQForm.prependBar tH I k K) z) := by
          funext z; simp only [map_mul, map_neg, hconj_k, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_; ring
        rw [heq, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_finsetSum Finset.univ fun k _ => hint_R I K k]
      simp_rw [hterm, ← Finset.mul_sum]
    rw [hL_sum, hR_sum]
    refine Finset.sum_congr rfl fun I _ => congrArg ((-koszulSign p) * ·) ?_
    have hsigmaL : (∑ J : MultiIdx n (r + 1), ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * ∫ z in S.Ω, PQForm.coeff v I (J.erase k.1 k.2) z *
          conj (dz k.1 (fun w => FormFiber.coeff (tH w) I J) z)) =
        ∑ p' ∈ Finset.univ.sigma (fun J : MultiIdx n (r + 1) => J.1.attach),
          wedgeSign p'.1.1 p'.2.1 * ∫ z in S.Ω,
            PQForm.coeff v I (p'.1.erase p'.2.1 p'.2.2) z *
              conj (dz p'.2.1 (fun w => FormFiber.coeff (tH w) I p'.1) z) :=
      (Finset.sum_sigma Finset.univ (fun J : MultiIdx n (r + 1) => J.1.attach)
        (fun p' => wedgeSign p'.1.1 p'.2.1 * ∫ z in S.Ω,
          PQForm.coeff v I (p'.1.erase p'.2.1 p'.2.2) z *
            conj (dz p'.2.1 (fun w => FormFiber.coeff (tH w) I p'.1) z))).symm
    have hsigmaR : (∑ K : MultiIdx n r, ∑ k : Fin n,
        ∫ z in S.Ω, PQForm.coeff v I K z * conj (dz k (PQForm.prependBar tH I k K) z)) =
        ∑ q' ∈ Finset.univ.sigma (fun K : MultiIdx n r => Finset.univ.filter (fun k : Fin n => k ∉ K.1)),
          ∫ z in S.Ω, PQForm.coeff v I q'.1 z * conj (dz q'.2 (PQForm.prependBar tH I q'.2 q'.1) z) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k ∉ K.1)]
      have h0 : ∑ x ∈ Finset.univ.filter (fun k : Fin n => ¬ k ∉ K.1),
          ∫ z in S.Ω, PQForm.coeff v I K z * conj (dz x (PQForm.prependBar tH I x K) z) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx_mem : x ∈ K.1 := by simpa using (Finset.mem_filter.mp hx).2
        have hpre0 : PQForm.prependBar tH I x K = 0 := funext fun w => by
          dsimp [PQForm.prependBar, FormFiber.prependBar]
          rw [prependCoeff_succ, formCoeffExt_of_mem _ hx_mem]
        have hdz0 : ∀ z, dz x (0 : Cn n → ℂ) z = 0 := fun z => by
          simp [dz, dzDir]
        simp [hpre0, hdz0]
      rw [h0, add_zero]
    rw [hsigmaL, hsigmaR]
    refine Finset.sum_bij'
      (fun p' _ => ⟨p'.1.erase p'.2.1 p'.2.2, p'.2.1⟩)
      (fun q' hq => ⟨MultiIdx.insert q'.2 q'.1 (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2,
        ⟨q'.2, MultiIdx.mem_insert_self _ _ _⟩⟩)
      (fun p' _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase p'.2.1 p'.1.1⟩⟩)
      (fun _ _ => Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩)
      (fun p' _ => by
        rcases p' with ⟨J, ⟨k, hk⟩⟩
        have hJ : MultiIdx.insert k (J.erase k hk) (Finset.notMem_erase k J.1) = J :=
          Subtype.ext (Finset.insert_erase hk)
        exact Sigma.ext hJ ((Subtype.heq_iff_coe_eq (fun x => by
          change x ∈ (MultiIdx.insert k (J.erase k hk) (Finset.notMem_erase k J.1)).1 ↔ x ∈ J.1
          rw [hJ])).mpr rfl))
      (fun q' hq => by
        rcases q' with ⟨K, k⟩
        have hk : k ∉ K.1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2
        ext1
        · exact Subtype.ext (Finset.erase_insert hk)
        · rfl)
      (fun p' _ => by
        rcases p' with ⟨J, ⟨k, hk⟩⟩
        have hnot : k ∉ (J.erase k hk).1 := Finset.notMem_erase k J.1
        have hins : MultiIdx.insert k (J.erase k hk) hnot = J := Subtype.ext (Finset.insert_erase hk)
        have hw : wedgeSign (J.erase k hk).1 k = wedgeSign J.1 k := by simp [wedgeSign]
        have hconj_w : conj (wedgeSign J.1 k) = wedgeSign J.1 k := by
          simp [wedgeSign, CConvexGromov.wedgeSign]
        have hpre_eq : PQForm.prependBar tH I k (J.erase k hk) =
            fun w => wedgeSign J.1 k * FormFiber.coeff (tH w) I J := funext fun w => by
          dsimp [PQForm.prependBar, FormFiber.prependBar]
          rw [prependCoeff_succ, formCoeffExt_of_notMem _ hnot, hins]
          simp [wedgeSign, FormFiber.coeff]
        have hdz_eq : ∀ z ∈ S.Ω, dz k (PQForm.prependBar tH I k (J.erase k hk)) z =
            wedgeSign J.1 k * dz k (fun w => FormFiber.coeff (tH w) I J) z := by
          intro z hz
          rw [hpre_eq]
          have hd_f : DifferentiableAt ℝ (fun w => FormFiber.coeff (tH w) I J) z :=
            (((contDiffOn_piLp (𝕜 := ℝ) 2).mp htH_cd (I, J)).differentiableOn (by simp)).differentiableAt
              (S.isOpen_Ω.mem_nhds hz)
          have hfd := fderiv_const_mul hd_f (wedgeSign J.1 k)
          simp only [dz, dzDir] at hfd ⊢
          have he1 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Cn.e k)) hfd
          have he2 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Complex.I • Cn.e k)) hfd
          simp only [smul_apply, smul_eq_mul] at he1 he2
          rw [he1, he2]; ring
        have hcongr_int : (∫ z in S.Ω, PQForm.coeff v I (J.erase k hk) z *
              conj (dz k (PQForm.prependBar tH I k (J.erase k hk)) z)) =
            ∫ z in S.Ω, wedgeSign J.1 k * (PQForm.coeff v I (J.erase k hk) z *
              conj (dz k (fun w => FormFiber.coeff (tH w) I J) z)) := by
          refine MeasureTheory.setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
          rw [hdz_eq z hz, map_mul, hconj_w]; ring
        rw [hcongr_int, MeasureTheory.integral_const_mul])

private lemma closure_halfSpaceOpen_aux (d : ℕ) :
    closure (C87.halfSpaceOpen d) = C87.halfSpaceClosed d := by
  have hprod : C87.halfSpaceOpen d =
      (Set.univ : Set (C87.TangentialSpace d)) ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C87.halfSpaceOpen]
  rw [hprod, closure_prod_eq, closure_univ, closure_Iio]
  ext y; simp [C87.halfSpaceClosed]

private lemma iteratedFDeriv_one_eq_curry_symm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : E → F) (x : E) :
    iteratedFDeriv ℝ 1 g x = (continuousMultilinearCurryFin1 ℝ E F).symm (fderiv ℝ g x) := by
  ext v
  simp [iteratedFDeriv_one_apply]

private lemma ck1_congr {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I O : Set E} (hI : IsOpen I) (hO : IsOpen O)
    {f g : E → F} (hf : C83.W9.CkInterClosureW9 1 I O f)
    (heq : Set.EqOn f g (O ∩ closure I)) :
    C83.W9.CkInterClosureW9 1 I O g := by
  refine ⟨hf.1.congr fun x hx => (heq ⟨hx.1, subset_closure hx.2⟩).symm,
    hf.2.1.congr heq.symm, fun m hm1 hmk => ?_⟩
  obtain rfl : m = 1 := by omega
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hf.2.2 1 le_rfl le_rfl
  refine ⟨D1, hD1_cont, fun x hx => ?_⟩
  have hevf : f =ᶠ[𝓝 x] g :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨O ∩ I, (hO.inter hI).mem_nhds hx,
      fun y hy => heq ⟨hy.1, subset_closure hy.2⟩⟩
  rw [hD1_eq x hx, iteratedFDeriv_one_eq_curry_symm, iteratedFDeriv_one_eq_curry_symm, hevf.fderiv_eq]

private lemma ck1_of_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {I O : Set E} (hO : IsOpen O)
    {f : E → F} (hf : ContDiffOn ℝ ∞ f O) :
    C83.W9.CkInterClosureW9 1 I O f := by
  refine ⟨(hf.mono Set.inter_subset_left).of_le (WithTop.coe_le_coe.mpr le_top),
    (hf.continuousOn.mono Set.inter_subset_left), fun m hm1 hmk => ?_⟩
  obtain rfl : m = 1 := by omega
  refine ⟨iteratedFDeriv ℝ 1 f, ?_, fun x hx => rfl⟩
  have hcont_w : ContinuousOn (iteratedFDerivWithin ℝ 1 f O) O :=
    hf.continuousOn_iteratedFDerivWithin (WithTop.coe_le_coe.mpr le_top) hO.uniqueDiffOn
  have hcont : ContinuousOn (iteratedFDeriv ℝ 1 f) O :=
    hcont_w.congr fun x hx => (iteratedFDerivWithin_of_isOpen 1 hO hx).symm
  exact hcont.mono Set.inter_subset_left

private lemma ck1_comp_clm {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) (L : F →L[ℝ] G)
    {f : E → F} (hf : C83.W9.CkInterClosureW9 1 I O f) :
    C83.W9.CkInterClosureW9 1 I O (fun x => L (f x)) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, L.continuous.comp_continuousOn hf.2.1, fun m hm1 hmk => ?_⟩
  obtain rfl : m = 1 := by omega
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hf.2.2 1 le_rfl le_rfl
  let curF := continuousMultilinearCurryFin1 ℝ E F
  let curG := continuousMultilinearCurryFin1 ℝ E G
  refine ⟨fun x => curG.symm (L.comp (curF (D1 x))), ?_, fun x hx => ?_⟩
  · have hL1 : ContinuousOn (fun x => curF (D1 x)) (O ∩ closure I) :=
      curF.continuous.comp_continuousOn hD1_cont
    have hL2 : ContinuousOn (fun x => L.comp (curF (D1 x))) (O ∩ closure I) :=
      ((ContinuousLinearMap.compL ℝ E F G L).continuous).comp_continuousOn hL1
    exact curG.symm.continuous.comp_continuousOn hL2
  · have hdiff : DifferentiableAt ℝ f x :=
      (hf.1.differentiableOn one_ne_zero).differentiableAt ((hO.inter hI).mem_nhds hx)
    have hcomp := (L.hasFDerivAt.comp x hdiff.hasFDerivAt).fderiv
    rw [iteratedFDeriv_one_eq_curry_symm]
    ext v
    simp only [curG, curF, hD1_eq x hx, iteratedFDeriv_one_apply, ContinuousLinearMap.comp_apply,
      continuousMultilinearCurryFin1_apply, continuousMultilinearCurryFin1_symm_apply]
    exact (congrArg (fun T : E →L[ℝ] G => T (v 0)) hcomp).symm

private lemma ck1_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O)
    {f g : E → ℂ} (hf : C83.W9.CkInterClosureW9 1 I O f)
    (hg : C83.W9.CkInterClosureW9 1 I O g) :
    C83.W9.CkInterClosureW9 1 I O (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, hf.2.1.mul hg.2.1, fun m hm1 hmk => ?_⟩
  obtain rfl : m = 1 := by omega
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := hf.2.2 1 le_rfl le_rfl
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 1 le_rfl le_rfl
  let cur := continuousMultilinearCurryFin1 ℝ E ℂ
  let mulCLM : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.mul ℝ ℂ
  let Lf : E → (E →L[ℝ] ℂ) := fun x => cur (Df x)
  let Lg : E → (E →L[ℝ] ℂ) := fun x => cur (Dg x)
  let D : E → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℂ :=
    fun x => cur.symm ((mulCLM (f x)).comp (Lg x) + (mulCLM (g x)).comp (Lf x))
  refine ⟨D, ?_, fun x hx => ?_⟩
  · have hLf : ContinuousOn Lf (O ∩ closure I) := cur.continuous.comp_continuousOn hDf_cont
    have hLg : ContinuousOn Lg (O ∩ closure I) := cur.continuous.comp_continuousOn hDg_cont
    have hB : Continuous (fun p : (ℂ →L[ℝ] ℂ) × (E →L[ℝ] ℂ) =>
        (ContinuousLinearMap.compL ℝ E ℂ ℂ) p.1 p.2) :=
      (ContinuousLinearMap.compL ℝ E ℂ ℂ).continuous₂
    have h1 : ContinuousOn (fun x => (mulCLM (f x)).comp (Lg x)) (O ∩ closure I) :=
      hB.comp_continuousOn ((mulCLM.continuous.comp_continuousOn hf.2.1).prodMk hLg)
    have h2 : ContinuousOn (fun x => (mulCLM (g x)).comp (Lf x)) (O ∩ closure I) :=
      hB.comp_continuousOn ((mulCLM.continuous.comp_continuousOn hg.2.1).prodMk hLf)
    exact cur.symm.continuous.comp_continuousOn (h1.add h2)
  · have hdf : DifferentiableAt ℝ f x :=
      (hf.1.differentiableOn one_ne_zero).differentiableAt ((hO.inter hI).mem_nhds hx)
    have hdg : DifferentiableAt ℝ g x :=
      (hg.1.differentiableOn one_ne_zero).differentiableAt ((hO.inter hI).mem_nhds hx)
    have hfd := fderiv_mul hdf hdg
    rw [iteratedFDeriv_one_eq_curry_symm]
    ext v
    have h1 := congrArg (fun T : E →L[ℝ] ℂ => T (v 0)) hfd
    simp only [D, cur, Lf, Lg, mulCLM, hDf_eq x hx, hDg_eq x hx, iteratedFDeriv_one_apply,
      continuousMultilinearCurryFin1_apply, continuousMultilinearCurryFin1_symm_apply,
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply', smul_apply, smul_eq_mul] at h1 ⊢
    exact h1.symm

private lemma ck1_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O)
    {f g : E → ℂ} (hf : C83.W9.CkInterClosureW9 1 I O f)
    (hg : C83.W9.CkInterClosureW9 1 I O g) :
    C83.W9.CkInterClosureW9 1 I O (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain rfl : m = 1 := by omega
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := hf.2.2 1 le_rfl le_rfl
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 1 le_rfl le_rfl
  refine ⟨fun x => Df x + Dg x, hDf_cont.add hDg_cont, fun x hx => ?_⟩
  rw [iteratedFDeriv_one_eq_curry_symm]
  ext v
  have hdf : DifferentiableAt ℝ f x :=
    (hf.1.differentiableOn one_ne_zero).differentiableAt ((hO.inter hI).mem_nhds hx)
  have hdg : DifferentiableAt ℝ g x :=
    (hg.1.differentiableOn one_ne_zero).differentiableAt ((hO.inter hI).mem_nhds hx)
  have hfd := fderiv_add hdf hdg
  have h1 := congrArg (fun T : E →L[ℝ] ℂ => T (v 0)) hfd
  simp only [add_apply, hDf_eq x hx, hDg_eq x hx, iteratedFDeriv_one_apply,
    continuousMultilinearCurryFin1_symm_apply] at h1 ⊢
  exact h1.symm

private lemma ck1_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) (s : Finset ι) {f : ι → E → ℂ}
    (hf : ∀ j ∈ s, C83.W9.CkInterClosureW9 1 I O (f j)) :
    C83.W9.CkInterClosureW9 1 I O (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact C83.W9.CkInterClosureW9.zero 1 I O
  | @insert j s hj ih =>
    have hhead := hf j (Finset.mem_insert_self j s)
    have htail := ih fun j' hj' => hf j' (Finset.mem_insert_of_mem hj')
    have heq : (fun x => ∑ k ∈ insert j s, f k x) = fun x => f j x + ∑ k ∈ s, f k x :=
      funext fun x => Finset.sum_insert hj
    rw [heq]
    exact ck1_add hI hO hhead htail

private lemma ck1_comp_diffeo {n : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {g : Cn n → ℂ} (hg : C83.W9.CkUpToBoundaryW9 1 S.Ω O g) :
    C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) (fun y => g (sys.Ψinv y)) := by
  let U := sys.Ψ '' O
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  have hU_open : IsOpen U := isOpen_image_of_subset_aux sys hO hO_sub
  have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
  have hclosure : closure H = Hcl := closure_halfSpaceOpen_aux _
  have hmap_open : Set.MapsTo sys.Ψinv (U ∩ H) (O ∩ S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hyH⟩
    have hzUc : z ∈ sys.Uc := hO_sub hzO
    have hr : S.r z < 0 := by
      change (sys.Ψ z).2 < 0 at hyH
      rwa [sys.last_eq_r z hzUc] at hyH
    rw [sys.left_inv z hzUc]
    exact ⟨hzO, (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)).mpr hr⟩
  have hmap_cl : Set.MapsTo sys.Ψinv (U ∩ Hcl) (O ∩ closure S.Ω) := by
    rintro y ⟨⟨z, hzO, rfl⟩, hycl⟩
    have hzUc : z ∈ sys.Uc := hO_sub hzO
    have hr : S.r z ≤ 0 := by
      change (sys.Ψ z).2 ≤ 0 at hycl
      rwa [sys.last_eq_r z hzUc] at hycl
    rw [sys.left_inv z hzUc]
    exact ⟨hzO, (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hzUc)).mpr hr⟩
  have hΨinv_cd : ContDiffOn ℝ 1 sys.Ψinv (U ∩ H) :=
    ((sys.smooth_Ψinv.mono hU_sub).mono Set.inter_subset_left).of_le (by simp)
  have hΨinv_cont : ContinuousOn sys.Ψinv (U ∩ Hcl) :=
    (sys.smooth_Ψinv.continuousOn.mono hU_sub).mono Set.inter_subset_left
  refine ⟨hg.1.comp hΨinv_cd hmap_open, ?_, fun m hm1 hmk => ?_⟩
  · rw [hclosure]
    exact hg.2.1.comp hΨinv_cont hmap_cl
  · obtain rfl : m = 1 := by omega
    obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 1 le_rfl le_rfl
    let curZ := continuousMultilinearCurryFin1 ℝ (Cn n) ℂ
    let curY := continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) ℂ
    let Lg : Cn n → (Cn n →L[ℝ] ℂ) := fun z => curZ (Dg z)
    let DΨinv : C87.ChartSpace n → (C87.ChartSpace n →L[ℝ] Cn n) := fderiv ℝ sys.Ψinv
    let D : C87.ChartSpace n → ContinuousMultilinearMap ℝ (fun _ : Fin 1 => C87.ChartSpace n) ℂ :=
      fun y => curY.symm ((Lg (sys.Ψinv y)).comp (DΨinv y))
    refine ⟨D, ?_, fun y hy => ?_⟩
    · rw [hclosure]
      have hLg_cont : ContinuousOn (fun y => Lg (sys.Ψinv y)) (U ∩ Hcl) :=
        (curZ.continuous.comp_continuousOn hDg_cont).comp hΨinv_cont hmap_cl
      have hDΨ_cd : ContDiffOn ℝ ∞ (fderiv ℝ sys.Ψinv) (sys.Ψ '' sys.Uc) :=
        sys.smooth_Ψinv.fderiv_of_isOpen sys.isOpen_image le_rfl
      have hDΨ_cont : ContinuousOn DΨinv (U ∩ Hcl) :=
        (hDΨ_cd.continuousOn.mono hU_sub).mono Set.inter_subset_left
      have hB : Continuous (fun p : (Cn n →L[ℝ] ℂ) × (C87.ChartSpace n →L[ℝ] Cn n) =>
          (ContinuousLinearMap.compL ℝ (C87.ChartSpace n) (Cn n) ℂ) p.1 p.2) :=
        (ContinuousLinearMap.compL ℝ (C87.ChartSpace n) (Cn n) ℂ).continuous₂
      exact curY.symm.continuous.comp_continuousOn (hB.comp_continuousOn (hLg_cont.prodMk hDΨ_cont))
    · have hyHcl : y ∈ U ∩ H := hy
      have hz_mem : sys.Ψinv y ∈ O ∩ S.Ω := hmap_open hyHcl
      have hdg : DifferentiableAt ℝ g (sys.Ψinv y) :=
        (hg.1.differentiableOn one_ne_zero).differentiableAt ((hO.inter S.isOpen_Ω).mem_nhds hz_mem)
      have hdψ : DifferentiableAt ℝ sys.Ψinv y :=
        ((sys.smooth_Ψinv.mono hU_sub).differentiableOn (by simp)).differentiableAt
          (hU_open.mem_nhds hyHcl.1)
      have hcomp := fderiv_comp y hdg hdψ
      rw [iteratedFDeriv_one_eq_curry_symm]
      ext v
      have h1 := congrArg (fun T : C87.ChartSpace n →L[ℝ] ℂ => T (v 0)) hcomp
      simp only [D, curY, curZ, Lg, DΨinv, hDg_eq (sys.Ψinv y) hz_mem, iteratedFDeriv_one_apply,
        continuousMultilinearCurryFin1_apply, continuousMultilinearCurryFin1_symm_apply,
        ContinuousLinearMap.comp_apply] at h1 ⊢
      exact h1.symm

private lemma ckUpToBoundary_coeffIJ {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p q} (hu : C83.W9.SmoothUpToBoundaryW9 S.Ω O u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    C83.W9.CkUpToBoundaryW9 1 S.Ω O (sys.coeffIJ u I J) := by
  have hu1 : C83.W9.CkInterClosureW9 1 S.Ω O u := hu 1
  have huIJ : ∀ (I' : MultiIdx n p) (J' : MultiIdx n q),
      C83.W9.CkInterClosureW9 1 S.Ω O (PQForm.coeff u I' J') := by
    intro I' J'
    exact ck1_comp_clm S.isOpen_Ω hO
      ((EuclideanSpace.proj ((I', J') : FormIdx n p q) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ)
      hu1
  have hLa : ∀ (a i : Fin n), ContDiffOn ℝ ∞ (fun z => sys.L a z i) O := fun a i =>
    ((contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L a) i).mono hO_sub
  have hdet1 : ∀ I' : MultiIdx n p,
      C83.W9.CkInterClosureW9 1 S.Ω O
        (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det) := by
    intro I'
    have hcd : ContDiffOn ℝ ∞
        (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det) O := by
      have heq : (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ r : Fin p, sys.L (I.toTuple r) z (I'.toTuple (σ r)) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by
          simp [C87.frameMatrix, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hLa _ _)
    exact ck1_of_contDiffOn hO hcd
  have hdet2 : ∀ J' : MultiIdx n q,
      C83.W9.CkInterClosureW9 1 S.Ω O
        (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det) := by
    intro J'
    have hcd : ContDiffOn ℝ ∞
        (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det) O := by
      have heq : (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin q),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ r : Fin q, conj (sys.L (J.toTuple r) z (J'.toTuple (σ r))) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by
          simp [C87.frameMatrix, Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
        (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hLa _ _))
    exact ck1_of_contDiffOn hO hcd
  have heq : sys.coeffIJ u I J =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff u I' J' z *
          ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det *
          (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det := by
    funext z
    simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff,
      C87.frameCoeff, C87.exteriorMap]
  rw [heq]
  exact ck1_sum S.isOpen_Ω hO Finset.univ fun I' _ =>
    ck1_sum S.isOpen_Ω hO Finset.univ fun J' _ =>
      ck1_mul S.isOpen_Ω hO (ck1_mul S.isOpen_Ω hO (huIJ I' J') (hdet1 I')) (hdet2 J')

private lemma ckOnHalfSpace_tildeCoeff {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {u : PQForm n p q} (hu : C83.W9.SmoothUpToBoundaryW9 S.Ω O u)
    (I : MultiIdx n p) (J : MultiIdx n q) :
    C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) (C83.W9.tildeCoeff sys u I J) := by
  have h1 := ck1_comp_diffeo sys hO hO_sub (ckUpToBoundary_coeffIJ sys hO hO_sub hu I J)
  refine ck1_congr (C87.isOpen_halfSpaceOpen _) (isOpen_image_of_subset_aux sys hO hO_sub) h1 ?_
  intro y hy
  rw [closure_halfSpaceOpen_aux] at hy
  have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hy.1
  have hy_le : y.2 ≤ 0 := hy.2
  simp [C83.W9.tildeCoeff, hy_Uc, hy_le]

private lemma supp_tildeCoeff_of_compact {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc)
    {K : Set (Cn n)} (hK : IsCompact K) (hKO : K ⊆ O ∩ closure S.Ω)
    {u : PQForm n p q} (hvan : ∀ z ∈ closure S.Ω, z ∉ K → u z = 0) :
    IsCompact (sys.Ψ '' K) ∧ sys.Ψ '' K ⊆ sys.Ψ '' O ∧
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        ∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ sys.Ψ '' K →
          C83.W9.tildeCoeff sys u I J y = 0 := by
  have hΨ_cont : ContinuousOn sys.Ψ K :=
    (sys.smooth_Ψ.continuousOn.mono hO_sub).mono fun _ hz => (hKO hz).1
  refine ⟨hK.image_of_continuousOn hΨ_cont, Set.image_mono (fun _ hz => (hKO hz).1), ?_⟩
  intro I J y hycl hynot
  by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
  · have hy_cl : y ∈ sys.Ψ '' (closure S.Ω ∩ sys.Uc) := by
      rw [sys.image_inter_closure]
      exact ⟨hyUc, hycl⟩
    rcases hy_cl with ⟨z, ⟨hzcl, hzUc⟩, rfl⟩
    have hznotK : z ∉ K := fun hzK => hynot ⟨z, hzK, rfl⟩
    have hu0 : u z = 0 := hvan z hzcl hznotK
    simp [C83.W9.tildeCoeff, hyUc, show (sys.Ψ z).2 ≤ 0 from hycl,
      sys.left_inv z hzUc, C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ,
      C87.formFrameCoeff, hu0]
  · simp [C83.W9.tildeCoeff, hyUc]

private lemma isAddHaar_chartSpace (n : ℕ) :
    (MeasureTheory.volume : MeasureTheory.Measure (C87.ChartSpace n)).IsAddHaarMeasure :=
  { toIsFiniteMeasureOnCompacts := inferInstance
    toIsAddLeftInvariant := by
      rw [MeasureTheory.Measure.volume_eq_prod]
      infer_instance
    toIsOpenPosMeasure := inferInstance }

private lemma l2Inner_pullback_chart {n p s : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (f g : PQForm n p s)
    (hvan_dom : ∀ z ∈ S.Ω, z ∉ O → S.fiberInner z (f z) (g z) = 0)
    (hvan_img : ∀ y ∈ C87.halfSpaceOpen (2 * n - 1), y ∉ sys.Ψ '' O →
      (∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ) = 0) :
    S.l2Inner f g =
      ∫ y in C87.halfSpaceOpen (2 * n - 1),
        (∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ) := by
  let U_dom := O ∩ S.Ω
  let U_img := sys.Ψ '' O ∩ C87.halfSpaceOpen (2 * n - 1)
  have hU_open : IsOpen U_dom := hO.inter S.isOpen_Ω
  have himg_eq : sys.Ψ '' U_dom = U_img := by
    ext y
    constructor
    · rintro ⟨z, ⟨hzO, hzΩ⟩, rfl⟩
      refine ⟨⟨z, hzO, rfl⟩, ?_⟩
      change (sys.Ψ z).2 < 0
      rw [sys.last_eq_r z (hO_sub hzO)]
      exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mp hzΩ
    · rintro ⟨⟨z, hzO, rfl⟩, hyH⟩
      have hr : S.r z < 0 := by
        change (sys.Ψ z).2 < 0 at hyH
        rwa [sys.last_eq_r z (hO_sub hzO)] at hyH
      exact ⟨z, ⟨hzO, (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mpr hr⟩, rfl⟩
  have hL_ind : S.l2Inner f g = ∫ z in U_dom, S.fiberInner z (f z) (g z) ∂S.dVg := by
    change ∫ z in S.Ω, S.fiberInner z (f z) (g z) ∂S.dVg = _
    rw [← MeasureTheory.integral_indicator S.isOpen_Ω.measurableSet,
      ← MeasureTheory.integral_indicator hU_open.measurableSet]
    congr 1; funext z
    by_cases hzΩ : z ∈ S.Ω
    · by_cases hzO : z ∈ O
      · simp [U_dom, hzO, hzΩ]
      · simp [U_dom, hzO, hzΩ, hvan_dom z hzΩ hzO]
    · simp [U_dom, hzΩ]
  have hΨ_open : IsOpen (sys.Ψ '' U_dom) :=
    isOpen_image_of_subset_aux sys hU_open (Set.inter_subset_left.trans hO_sub)
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (MeasureTheory.volume.restrict U_dom) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).mono_measure
      (MeasureTheory.Measure.restrict_mono Set.inter_subset_right le_rfl) |>.ennreal_ofReal
  have hmapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' U_dom) U_dom := by
    rintro y ⟨z, hz, rfl⟩
    rw [sys.left_inv z (hO_sub hz.1)]
    exact hz
  have := isAddHaar_chartSpace n
  have hcov := Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_complex
    (C87.cnToChartCLE S.hn) (cnToChartCLE_measurePreserving S.hn) hΨ_open
    ((sys.smooth_Ψinv.mono (Set.image_mono (Set.inter_subset_left.trans hO_sub))).differentiableOn (by simp))
    (Set.mapsTo_image sys.Ψ U_dom) hmapsΨ
    (fun z hz => sys.left_inv z (hO_sub hz.1))
    (fun y hy => by rcases hy with ⟨z, hz, rfl⟩; rw [sys.left_inv z (hO_sub hz.1)])
    hU_open.measurableSet Set.Subset.rfl hκ_aem
    (fun z hz => (S.kappa_pos (S.sub_Nhd hz.2)).le)
    (fun z => S.fiberInner z (f z) (g z))
  have hL_pull : (∫ z in U_dom, S.fiberInner z (f z) (g z) ∂S.dVg) =
      ∫ y in U_img, (∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ) := by
    change ∫ z in U_dom, S.fiberInner z (f z) (g z)
        ∂MeasureTheory.volume.withDensity (fun z => ENNReal.ofReal (S.kappa z)) = _
    rw [hcov, himg_eq]
    refine MeasureTheory.setIntegral_congr_fun
      (isOpen_image_of_subset_aux sys hO hO_sub |>.inter (C87.isOpen_halfSpaceOpen _)).measurableSet
      fun y hy => ?_
    have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hO_sub hy.1
    have hy_le : y.2 ≤ 0 := le_of_lt hy.2
    have hinv_Uc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hy_Uc
    have hf_eq : S.fiberInner (sys.Ψinv y) (f (sys.Ψinv y)) (g (sys.Ψinv y)) =
        ∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys g c.1 c.2 y) := by
      rw [sys.fiberInner_eq_orthoInner f g hinv_Uc, C87.orthoInner, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
      simp [C83.W9.tildeCoeff, hy_Uc, hy_le, C83.W9.AdmissibleSystem.formCoeff,
        C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ]
    rw [hf_eq]
    rfl
  have hR_ind : (∫ y in U_img, (∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ)) =
      ∫ y in C87.halfSpaceOpen (2 * n - 1),
        (∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ) := by
    rw [← MeasureTheory.integral_indicator (isOpen_image_of_subset_aux sys hO hO_sub |>.inter
        (C87.isOpen_halfSpaceOpen _)).measurableSet,
      ← MeasureTheory.integral_indicator (C87.isOpen_halfSpaceOpen _).measurableSet]
    congr 1; funext y
    by_cases hyH : y ∈ C87.halfSpaceOpen (2 * n - 1)
    · by_cases hyO : y ∈ sys.Ψ '' O
      · simp [hyO, hyH]
      · simp [hyO, hyH, hvan_img y hyH hyO]
    · simp [hyH]
  rw [hL_ind, hL_pull, hR_ind]

private lemma integrableOn_halfSpace_ck1 {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (_hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {K' : Set (C87.ChartSpace n)} (hK' : IsCompact K') (hK'U : K' ⊆ sys.Ψ '' O)
    {coeff f h : C87.ChartSpace n → ℂ}
    (hcoeff : ContinuousOn coeff (sys.Ψ '' O ∩ C87.halfSpaceClosed (2 * n - 1)))
    (hf : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) f)
    (hh : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) h)
    (hsupp : (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → f y = 0) ∨
      (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → h y = 0)) :
    MeasureTheory.IntegrableOn
      (fun y => coeff y * f y * h y * (sys.tildeKappa y : ℂ)) (C87.halfSpaceOpen (2 * n - 1)) := by
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  let T := K' ∩ Hcl
  have hT_comp : IsCompact T := hK'.inter_right (C87.isClosed_halfSpaceClosed _)
  have hT_sub : T ⊆ sys.Ψ '' O ∩ Hcl := fun _ hy => ⟨hK'U hy.1, hy.2⟩
  have hk_cont : ContinuousOn (fun y => (sys.tildeKappa y : ℂ)) (sys.Ψ '' O ∩ Hcl) :=
    (Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_tildeKappa.continuousOn).mono
      (Set.inter_subset_left.trans (Set.image_mono hO_sub))
  have hf_cont : ContinuousOn f (sys.Ψ '' O ∩ Hcl) := by
    simpa [closure_halfSpaceOpen_aux] using hf.2.1
  have hh_cont : ContinuousOn h (sys.Ψ '' O ∩ Hcl) := by
    simpa [closure_halfSpaceOpen_aux] using hh.2.1
  have hG_cont : ContinuousOn (fun y => coeff y * f y * h y * (sys.tildeKappa y : ℂ)) T :=
    (((hcoeff.mul hf_cont).mul hh_cont).mul hk_cont).mono hT_sub
  have hint_ind : MeasureTheory.IntegrableOn
      (T.indicator fun y => coeff y * f y * h y * (sys.tildeKappa y : ℂ)) H :=
    ((hG_cont.integrableOn_compact hT_comp).integrable_indicator hT_comp.measurableSet).integrableOn
  refine hint_ind.congr_fun (fun y hyH => ?_) (C87.isOpen_halfSpaceOpen _).measurableSet
  have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hyH)
  by_cases hyK : y ∈ K'
  · simp [T, hyK, hycl]
  · have hnotT : y ∉ T := fun hm => hyK hm.1
    rw [Set.indicator_of_notMem hnotT]
    rcases hsupp with hf0 | hh0
    · simp [hf0 y hycl hyK]
    · simp [hh0 y hycl hyK]

private lemma integrableOn_halfSpace_partial_ck1 {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (_hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {K' : Set (C87.ChartSpace n)} (hK' : IsCompact K') (hK'U : K' ⊆ sys.Ψ '' O)
    (i : Fin (2 * n)) {coeff g h : C87.ChartSpace n → ℂ}
    (hcoeff : ContinuousOn coeff (sys.Ψ '' O ∩ C87.halfSpaceClosed (2 * n - 1)))
    (hg : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) g)
    (hh : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) h)
    (hsupp : (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → g y = 0) ∨
      (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → h y = 0)) :
    MeasureTheory.IntegrableOn
      (fun y => coeff y * C87.partialChart i g y * h y * (sys.tildeKappa y : ℂ))
      (C87.halfSpaceOpen (2 * n - 1)) := by
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  let T := K' ∩ Hcl
  have hT_comp : IsCompact T := hK'.inter_right (C87.isClosed_halfSpaceClosed _)
  have hT_sub : T ⊆ sys.Ψ '' O ∩ Hcl := fun _ hy => ⟨hK'U hy.1, hy.2⟩
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 1 le_rfl le_rfl
  rw [closure_halfSpaceOpen_aux] at hDg_cont
  let cur := continuousMultilinearCurryFin1 ℝ (C87.ChartSpace n) ℂ
  let Dpg : C87.ChartSpace n → ℂ := fun y => cur (Dg y) (C87.chartBasisVec n i)
  have hDpg_cont : ContinuousOn Dpg (sys.Ψ '' O ∩ Hcl) :=
    ((ContinuousLinearMap.apply ℝ ℂ (C87.chartBasisVec n i)).continuous.comp
      cur.continuous).comp_continuousOn hDg_cont
  have hk_cont : ContinuousOn (fun y => (sys.tildeKappa y : ℂ)) (sys.Ψ '' O ∩ Hcl) :=
    (Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_tildeKappa.continuousOn).mono
      (Set.inter_subset_left.trans (Set.image_mono hO_sub))
  have hh_cont : ContinuousOn h (sys.Ψ '' O ∩ Hcl) := by
    simpa [closure_halfSpaceOpen_aux] using hh.2.1
  have hG_cont : ContinuousOn (fun y => coeff y * Dpg y * h y * (sys.tildeKappa y : ℂ)) T :=
    (((hcoeff.mul hDpg_cont).mul hh_cont).mul hk_cont).mono hT_sub
  have hint_ind : MeasureTheory.IntegrableOn
      (T.indicator fun y => coeff y * Dpg y * h y * (sys.tildeKappa y : ℂ)) H :=
    ((hG_cont.integrableOn_compact hT_comp).integrable_indicator hT_comp.measurableSet).integrableOn
  refine hint_ind.congr_fun (fun y hyH => ?_) (C87.isOpen_halfSpaceOpen _).measurableSet
  have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hyH)
  by_cases hyK : y ∈ K'
  · have hyT : y ∈ T := ⟨hyK, hycl⟩
    simp only [Set.indicator_of_mem hyT]
    have hDpg_eq : Dpg y = C87.partialChart i g y := by
      simp [Dpg, cur, hDg_eq y ⟨hK'U hyK, hyH⟩, iteratedFDeriv_one_apply, C87.partialChart]
    rw [hDpg_eq]
  · have hnotT : y ∉ T := fun hm => hyK hm.1
    rw [Set.indicator_of_notMem hnotT]
    rcases hsupp with hg0 | hh0
    · have hloc : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [((C87.isOpen_halfSpaceOpen _).inter hK'.isClosed.isOpen_compl).mem_nhds
          ⟨hyH, hyK⟩] with w hw
        exact hg0 w (le_of_lt (show w.2 < 0 from hw.1)) hw.2
      have hp0 : C87.partialChart i g y = 0 := by
        simp [C87.partialChart, hloc.fderiv_eq]
      simp [hp0]
    · simp [hh0 y hycl hyK]

private lemma ck1_conj {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {f : E → ℂ}
    (hf : C83.W9.CkInterClosureW9 1 I O f) :
    C83.W9.CkInterClosureW9 1 I O (fun x => conj (f x)) :=
  ck1_comp_clm hI hO (Complex.conjCLE : ℂ →L[ℝ] ℂ) hf

private lemma integrable_bdry_ck1 {n : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO_sub : O ⊆ sys.Uc)
    {K' : Set (C87.ChartSpace n)} (hK' : IsCompact K') (hK'U : K' ⊆ sys.Ψ '' O)
    {coeff f h : C87.ChartSpace n → ℂ}
    (hcoeff : ContinuousOn coeff (sys.Ψ '' O ∩ C87.halfSpaceClosed (2 * n - 1)))
    (hf : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) f)
    (hh : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) h)
    (hsupp : (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → f y = 0) ∨
      (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → h y = 0)) :
    MeasureTheory.Integrable (fun x' : C87.TangentialSpace (2 * n - 1) =>
      coeff (x', 0) * f (x', 0) * h (x', 0) * (sys.tildeKappa (x', 0) : ℂ)) := by
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  let K_tan : Set (C87.TangentialSpace (2 * n - 1)) :=
    Prod.fst '' (K' ∩ {y : C87.ChartSpace n | y.2 = 0})
  have hKtan_comp : IsCompact K_tan :=
    (hK'.inter_right (isClosed_eq continuous_snd continuous_const)).image continuous_fst
  have hmap : Set.MapsTo (fun x' : C87.TangentialSpace (2 * n - 1) => (x', (0 : ℝ)))
      K_tan (sys.Ψ '' O ∩ Hcl) := by
    rintro x' ⟨⟨x₁, t₁⟩, ⟨hmem, ht0⟩, rfl⟩
    change t₁ = 0 at ht0
    subst ht0
    exact ⟨hK'U hmem, show ((x₁, (0 : ℝ)).1, (0 : ℝ)).2 ≤ 0 from le_rfl⟩
  have hk_cont : ContinuousOn (fun y => (sys.tildeKappa y : ℂ)) (sys.Ψ '' O ∩ Hcl) :=
    (Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_tildeKappa.continuousOn).mono
      (Set.inter_subset_left.trans (Set.image_mono hO_sub))
  have hf_cont : ContinuousOn f (sys.Ψ '' O ∩ Hcl) := by
    simpa [closure_halfSpaceOpen_aux] using hf.2.1
  have hh_cont : ContinuousOn h (sys.Ψ '' O ∩ Hcl) := by
    simpa [closure_halfSpaceOpen_aux] using hh.2.1
  have hG_cont : ContinuousOn (fun x' : C87.TangentialSpace (2 * n - 1) =>
      coeff (x', 0) * f (x', 0) * h (x', 0) * (sys.tildeKappa (x', 0) : ℂ)) K_tan :=
    (((hcoeff.mul hf_cont).mul hh_cont).mul hk_cont).comp
      (continuous_id.prodMk continuous_const).continuousOn hmap
  have hint := (hG_cont.integrableOn_compact (μ := MeasureTheory.volume) hKtan_comp).integrable_indicator
    hKtan_comp.measurableSet
  refine hint.congr (Filter.Eventually.of_forall fun x' => ?_)
  by_cases hx' : x' ∈ K_tan
  · rw [Set.indicator_of_mem hx']
  · have hnotK : (x', (0 : ℝ)) ∉ K' := fun hm => hx' ⟨(x', 0), ⟨hm, rfl⟩, rfl⟩
    have h0cl : (x', (0 : ℝ)) ∈ Hcl := show (x', (0 : ℝ)).2 ≤ 0 from le_rfl
    rw [Set.indicator_of_notMem hx']
    rcases hsupp with hf0 | hh0
    · simp [hf0 (x', 0) h0cl hnotK]
    · simp [hh0 (x', 0) h0cl hnotK]

private lemma green_of_admissibleSystem_scalar {n p r : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (a : FormIdx n p (r + 1)) (b : FormIdx n p r)
    {fb ua : C87.ChartSpace n → ℂ}
    (hfb : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) fb)
    (hua : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) ua)
    {K' : Set (C87.ChartSpace n)} (hK' : IsCompact K') (hK'U : K' ⊆ sys.Ψ '' O)
    (hsupp : (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → fb y = 0) ∨
      (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → ua y = 0)) :
    (∫ y in C87.halfSpaceOpen (2 * n - 1),
      ((∑ i : Fin (2 * n - 1), chartD1Tan S sys i y a b * chartTanDeriv i fb y) +
        (sys.aFn y : ℂ) * chartS1 n p r a b * chartNormDeriv S.hn fb y +
        chartD1Zero S sys y a b * fb y) * conj (ua y) * (sys.tildeKappa y : ℂ)) =
      (∫ y in C87.halfSpaceOpen (2 * n - 1),
        fb y * conj (
          (∑ i : Fin (2 * n - 1),
            chartD2Tan S sys (q := r + 1) i y b a * chartTanDeriv i ua y) +
          (sys.aFn y : ℂ) * chartS2 n p (r + 1) b a * chartNormDeriv S.hn ua y +
          chartD2Zero S sys (q := r + 1) y b a * ua y) * (sys.tildeKappa y : ℂ)) +
      ∫ x' : C87.TangentialSpace (2 * n - 1),
        (sys.aFn (x', 0) : ℂ) * chartS1 n p r a b * fb (x', 0) * conj (ua (x', 0)) *
          (sys.tildeKappa (x', 0) : ℂ) := by
  classical
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  let c : Fin (2 * n) → C87.ChartSpace n → ℂ := fun i y =>
    if h : i.1 < 2 * n - 1 then chartD1Tan S sys ⟨i.1, h⟩ y a b
    else (sys.aFn y : ℂ) * chartS1 n p r a b
  have hc_cd : ∀ i : Fin (2 * n), ContDiffOn ℝ ∞ (c i) (sys.Ψ '' sys.Uc) := by
    intro i
    by_cases hi : i.1 < 2 * n - 1
    · simpa [c, hi] using contDiffOn_chartD1Tan S sys ⟨i.1, hi⟩ a b
    · have heq : c i = fun y => (sys.aFn y : ℂ) * chartS1 n p r a b := funext fun y => by
        simp [c, hi]
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mul contDiffOn_const
  have hua_conj_ck : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) (fun y => conj (ua y)) :=
    ck1_comp_clm (C87.isOpen_halfSpaceOpen _) (isOpen_image_of_subset_aux sys hO hO_sub)
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) hua
  have hsupp' : (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ sys.Ψ '' O ∧
        ∀ y ∈ Hcl, y ∉ K → fb y = 0) ∨
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ K ⊆ sys.Ψ '' O ∧
        ∀ y ∈ Hcl, y ∉ K → conj (ua y) = 0) := by
    rcases hsupp with hfb0 | hua0
    · exact Or.inl ⟨K', hK', hK'U, hfb0⟩
    · exact Or.inr ⟨K', hK', hK'U, fun y hycl hyK => by simp [hua0 y hycl hyK]⟩
  have hgreen := C83.W9.greenScalar S sys c hc_cd hO hO_sub fb (fun y => conj (ua y))
    hfb hua_conj_ck hsupp'
  dsimp only at hgreen
  have hc_normal : c (C87.chartNormalIdx S.hn) =
      fun y => (sys.aFn y : ℂ) * chartS1 n p r a b := by
    funext y
    have hnot : ¬ (C87.chartNormalIdx S.hn).1 < 2 * n - 1 := by
      simp [C87.chartNormalIdx]
    simp [c, hnot]
  have hX_eq : ∀ (g : C87.ChartSpace n → ℂ) (y : C87.ChartSpace n),
      (∑ i : Fin (2 * n), c i y * C87.partialChart i g y) =
        (∑ i : Fin (2 * n - 1), chartD1Tan S sys i y a b * chartTanDeriv i g y) +
          (sys.aFn y : ℂ) * chartS1 n p r a b * chartNormDeriv S.hn g y := by
    intro g y
    have heq : (∑ i : Fin (2 * n), c i y * C87.partialChart i g y) =
        ∑ k : Fin ((2 * n - 1) + 1),
          c (Fin.cast (by have := S.hn; omega) k) y *
            C87.partialChart (Fin.cast (by have := S.hn; omega) k) g y := by
      rw [← Fintype.sum_equiv
        (Fin.castOrderIso (by have := S.hn; omega : (2 * n - 1) + 1 = 2 * n)).toEquiv]
      intro k; rfl
    rw [heq, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hidx : Fin.cast (by have := S.hn; omega : (2 * n - 1) + 1 = 2 * n) i.castSucc =
          ⟨i.1, by have := i.isLt; omega⟩ := Fin.ext rfl
      rw [hidx]
      simp [c, i.isLt, chartTanDeriv]
    · have hl : Fin.cast (by have := S.hn; omega : (2 * n - 1) + 1 = 2 * n) (Fin.last (2 * n - 1)) =
          C87.chartNormalIdx S.hn := Fin.ext (by simp [C87.chartNormalIdx])
      rw [hl, hc_normal]
      rfl
  have hdiv_eq : ∀ y : C87.ChartSpace n,
      ((sys.tildeKappa y)⁻¹ : ℂ) *
          (∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) =
        ((sys.tildeKappa y)⁻¹ : ℂ) *
          ((∑ i : Fin (2 * n - 1), C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
              (fun w => chartD1Tan S sys i w a b * (sys.tildeKappa w : ℂ)) y) +
            C87.partialChart (C87.chartNormalIdx S.hn)
              (fun w => (sys.aFn w : ℂ) * chartS1 n p r a b * (sys.tildeKappa w : ℂ)) y) := by
    intro y
    congr 1
    have heq : (∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) =
        ∑ k : Fin ((2 * n - 1) + 1),
          C87.partialChart (Fin.cast (by have := S.hn; omega) k)
            (fun w => c (Fin.cast (by have := S.hn; omega) k) w * (sys.tildeKappa w : ℂ)) y := by
      rw [← Fintype.sum_equiv
        (Fin.castOrderIso (by have := S.hn; omega : (2 * n - 1) + 1 = 2 * n)).toEquiv]
      intro k; rfl
    rw [heq, Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hidx : Fin.cast (by have := S.hn; omega : (2 * n - 1) + 1 = 2 * n) i.castSucc =
          ⟨i.1, by have := i.isLt; omega⟩ := Fin.ext rfl
      rw [hidx]
      have hfn : (fun w => c ⟨i.1, by have := i.isLt; omega⟩ w * (sys.tildeKappa w : ℂ)) =
          fun w => chartD1Tan S sys i w a b * (sys.tildeKappa w : ℂ) := funext fun w => by
        simp [c, i.isLt]
      rw [hfn]
    · have hl : Fin.cast (by have := S.hn; omega : (2 * n - 1) + 1 = 2 * n) (Fin.last (2 * n - 1)) =
          C87.chartNormalIdx S.hn := Fin.ext (by simp [C87.chartNormalIdx])
      rw [hl, hc_normal]
  have hc_cont : ∀ i : Fin (2 * n), ContinuousOn (c i) (sys.Ψ '' O ∩ Hcl) := fun i =>
    ((hc_cd i).continuousOn.mono (Set.image_mono hO_sub)).mono Set.inter_subset_left
  have hD1Z_cont : ContinuousOn (fun y => chartD1Zero S sys y a b) (sys.Ψ '' O ∩ Hcl) :=
    ((contDiffOn_chartD1Zero S sys a b).continuousOn.mono (Set.image_mono hO_sub)).mono
      Set.inter_subset_left
  have hua_supp : (∀ y ∈ Hcl, y ∉ K' → fb y = 0) ∨ (∀ y ∈ Hcl, y ∉ K' → conj (ua y) = 0) := by
    rcases hsupp with hfb0 | hua0
    · exact Or.inl hfb0
    · exact Or.inr fun y hycl hyK => by simp [hua0 y hycl hyK]
  have hint_Xf : MeasureTheory.IntegrableOn
      (fun y => (∑ i : Fin (2 * n), c i y * C87.partialChart i fb y) * conj (ua y) *
        (sys.tildeKappa y : ℂ)) H := by
    have heq : (fun y => (∑ i : Fin (2 * n), c i y * C87.partialChart i fb y) * conj (ua y) *
          (sys.tildeKappa y : ℂ)) =
        fun y => ∑ i : Fin (2 * n), c i y * C87.partialChart i fb y * conj (ua y) *
          (sys.tildeKappa y : ℂ) := by
      funext y; rw [Finset.sum_mul, Finset.sum_mul]
    rw [heq]
    exact MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
      integrableOn_halfSpace_partial_ck1 sys hO hO_sub hK' hK'U i (hc_cont i) hfb hua_conj_ck hua_supp
  have hint_D0 : MeasureTheory.IntegrableOn
      (fun y => (chartD1Zero S sys y a b * fb y) * conj (ua y) * (sys.tildeKappa y : ℂ)) H :=
    integrableOn_halfSpace_ck1 sys hO hO_sub hK' hK'U hD1Z_cont hfb hua_conj_ck hua_supp
  have hint_Xh : MeasureTheory.IntegrableOn
      (fun y => -(fb y * ((∑ i : Fin (2 * n), c i y * C87.partialChart i (fun w => conj (ua w)) y) +
          ((sys.tildeKappa y)⁻¹ : ℂ) *
            (∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) *
            conj (ua y)) * (sys.tildeKappa y : ℂ))) H := by
    have hdiv_cd : ContDiffOn ℝ ∞ (fun y => ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y)
        (sys.Ψ '' sys.Uc) := by
      have hk := Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa
      have hki := hk.inv fun y hy => Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos hy).ne'
      exact hki.mul (ContDiffOn.sum fun i _ => contDiffOn_partialChart sys.isOpen_image
        ((hc_cd i).mul hk) i)
    have hdiv_cont : ContinuousOn (fun y => ((sys.tildeKappa y)⁻¹ : ℂ) *
        ∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y)
        (sys.Ψ '' O ∩ Hcl) :=
      (hdiv_cd.continuousOn.mono (Set.image_mono hO_sub)).mono Set.inter_subset_left
    have hsum_int : MeasureTheory.IntegrableOn
        (fun y => (∑ i : Fin (2 * n),
            c i y * fb y * C87.partialChart i (fun w => conj (ua w)) y * (sys.tildeKappa y : ℂ)) +
          (((sys.tildeKappa y)⁻¹ : ℂ) *
            ∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) *
            fb y * conj (ua y) * (sys.tildeKappa y : ℂ)) H :=
      (MeasureTheory.integrable_finsetSum Finset.univ fun i _ =>
        integrableOn_halfSpace_partial_ck1 sys hO hO_sub hK' hK'U i (hc_cont i)
          hua_conj_ck hfb (by rcases hua_supp with ha | hb; exact Or.inr ha; exact Or.inl hb) |>.congr_fun
            (fun y _ => by ring) (C87.isOpen_halfSpaceOpen _).measurableSet).add
        (integrableOn_halfSpace_ck1 sys hO hO_sub hK' hK'U hdiv_cont hfb hua_conj_ck hua_supp)
    exact (hsum_int.neg).congr_fun (fun y _ => by
      change -((∑ i : Fin (2 * n), c i y * fb y * C87.partialChart i (fun w => conj (ua w)) y *
            (sys.tildeKappa y : ℂ)) +
          (((sys.tildeKappa y)⁻¹ : ℂ) *
            ∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) *
            fb y * conj (ua y) * (sys.tildeKappa y : ℂ)) =
        -(fb y * ((∑ i : Fin (2 * n), c i y * C87.partialChart i (fun w => conj (ua w)) y) +
            ((sys.tildeKappa y)⁻¹ : ℂ) *
              (∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) *
              conj (ua y)) * (sys.tildeKappa y : ℂ))
      rw [neg_inj]
      have h1 : (∑ i : Fin (2 * n), c i y * fb y *
          C87.partialChart i (fun w => conj (ua w)) y * (sys.tildeKappa y : ℂ)) =
          fb y * (∑ i : Fin (2 * n), c i y * C87.partialChart i (fun w => conj (ua w)) y) *
            (sys.tildeKappa y : ℂ) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h1]
      ring) (C87.isOpen_halfSpaceOpen _).measurableSet
  have hL_split : (∫ y in H,
        ((∑ i : Fin (2 * n - 1), chartD1Tan S sys i y a b * chartTanDeriv i fb y) +
          (sys.aFn y : ℂ) * chartS1 n p r a b * chartNormDeriv S.hn fb y +
          chartD1Zero S sys y a b * fb y) * conj (ua y) * (sys.tildeKappa y : ℂ)) =
      (∫ y in H, (∑ i : Fin (2 * n), c i y * C87.partialChart i fb y) * conj (ua y) *
          (sys.tildeKappa y : ℂ)) +
        ∫ y in H, (chartD1Zero S sys y a b * fb y) * conj (ua y) * (sys.tildeKappa y : ℂ) := by
    rw [← MeasureTheory.integral_add hint_Xf hint_D0]
    refine MeasureTheory.setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet fun y _ => ?_
    rw [hX_eq fb y]; ring
  have hadd_rhs : (∫ y in H, -(fb y * ((∑ i : Fin (2 * n), c i y * C87.partialChart i (fun w => conj (ua w)) y) +
          ((sys.tildeKappa y)⁻¹ : ℂ) *
            (∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) *
            conj (ua y)) * (sys.tildeKappa y : ℂ))) +
        (∫ y in H, (chartD1Zero S sys y a b * fb y) * conj (ua y) * (sys.tildeKappa y : ℂ)) =
      ∫ y in H,
        fb y * conj (
          (∑ i : Fin (2 * n - 1),
            chartD2Tan S sys (q := r + 1) i y b a * chartTanDeriv i ua y) +
          (sys.aFn y : ℂ) * chartS2 n p (r + 1) b a * chartNormDeriv S.hn ua y +
          chartD2Zero S sys (q := r + 1) y b a * ua y) * (sys.tildeKappa y : ℂ) := by
    rw [← MeasureTheory.integral_add hint_Xh hint_D0]
    have hU_open : IsOpen (sys.Ψ '' O) := isOpen_image_of_subset_aux sys hO hO_sub
    have hHO_open : IsOpen (sys.Ψ '' O ∩ H) := hU_open.inter (C87.isOpen_halfSpaceOpen _)
    have hua_diff : ∀ y ∈ sys.Ψ '' O ∩ H, DifferentiableAt ℝ ua y := fun y hy =>
      (hua.1.differentiableOn one_ne_zero).differentiableAt (hHO_open.mem_nhds hy)
    have hrhs_in : ∀ y ∈ H,
        -(fb y * ((∑ i : Fin (2 * n), c i y * C87.partialChart i (fun w => conj (ua w)) y) +
            ((sys.tildeKappa y)⁻¹ : ℂ) *
              (∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y) *
              conj (ua y)) * (sys.tildeKappa y : ℂ)) +
          (chartD1Zero S sys y a b * fb y) * conj (ua y) * (sys.tildeKappa y : ℂ) =
        fb y * conj (
          (∑ i : Fin (2 * n - 1),
            chartD2Tan S sys (q := r + 1) i y b a * chartTanDeriv i ua y) +
          (sys.aFn y : ℂ) * chartS2 n p (r + 1) b a * chartNormDeriv S.hn ua y +
          chartD2Zero S sys (q := r + 1) y b a * ua y) * (sys.tildeKappa y : ℂ) := by
      intro y hyH
      by_cases hyO : y ∈ sys.Ψ '' O
      · have hdiff : DifferentiableAt ℝ ua y := hua_diff y ⟨hyO, hyH⟩
        have hpc : ∀ i : Fin (2 * n),
            C87.partialChart i (fun w => conj (ua w)) y = conj (C87.partialChart i ua y) :=
          fun i => partialChart_conj i ua hdiff
        have hXconj : (∑ i : Fin (2 * n), c i y * C87.partialChart i (fun w => conj (ua w)) y) =
            (∑ i : Fin (2 * n - 1), chartD1Tan S sys i y a b * conj (chartTanDeriv i ua y)) +
              (sys.aFn y : ℂ) * chartS1 n p r a b * conj (chartNormDeriv S.hn ua y) := by
          rw [hX_eq (fun w => conj (ua w)) y]
          simp only [chartTanDeriv, chartNormDeriv, hpc]
        have hD2tan : ∀ i : Fin (2 * n - 1),
            conj (chartD2Tan S sys (q := r + 1) i y b a * chartTanDeriv i ua y) =
              -(chartD1Tan S sys i y a b * conj (chartTanDeriv i ua y)) := fun i => by
          change conj ((-conj (chartD1Tan S sys (q := r) i y a b)) * chartTanDeriv i ua y) = _
          simp only [map_mul, map_neg, Complex.conj_conj]; ring
        have hD2norm : conj ((sys.aFn y : ℂ) * chartS2 n p (r + 1) b a * chartNormDeriv S.hn ua y) =
            -((sys.aFn y : ℂ) * chartS1 n p r a b * conj (chartNormDeriv S.hn ua y)) := by
          rw [← neg_chartS1_succ_eq_chartS2 S.hn a b]
          simp only [map_mul, map_neg, Complex.conj_ofReal, conj_chartS1]
          ring
        have hD2zero : conj (chartD2Zero S sys (q := r + 1) y b a * ua y) =
            chartD1Zero S sys y a b * conj (ua y) -
              (((sys.tildeKappa y)⁻¹ : ℂ) *
                (∑ i : Fin (2 * n), C87.partialChart i (fun w => c i w * (sys.tildeKappa w : ℂ)) y)) *
                conj (ua y) := by
          rw [hdiv_eq y]
          change conj ((conj (chartD1Zero S sys (q := r) y a b) -
            conj (((sys.tildeKappa y : ℂ)⁻¹) * _)) * ua y) = _
          simp only [map_mul, map_sub, Complex.conj_conj]; ring
        rw [hXconj]
        simp only [map_add, map_sum, hD2tan, hD2norm, hD2zero, Finset.sum_neg_distrib,
          sub_eq_add_neg]
        simp only [mul_add, add_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
        ring
      · have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hyH)
        have hyK : y ∉ K' := fun h => hyO (hK'U h)
        rcases hsupp with hfb0 | hua0
        · simp [hfb0 y hycl hyK]
        · have hloc : ua =ᶠ[𝓝 y] 0 := by
            filter_upwards [((C87.isOpen_halfSpaceOpen _).inter hK'.isClosed.isOpen_compl).mem_nhds
              ⟨hyH, hyK⟩] with w hw
            exact hua0 w (le_of_lt (show w.2 < 0 from hw.1)) hw.2
          have hc0 : (fun w => conj (ua w)) =ᶠ[𝓝 y] 0 := by
            filter_upwards [hloc] with w hw; simp [hw]
          have hpc0 : ∀ i : Fin (2 * n), C87.partialChart i ua y = 0 := fun i => by
            simp [C87.partialChart, hloc.fderiv_eq]
          have hpc1 : ∀ i : Fin (2 * n), C87.partialChart i (fun w => conj (ua w)) y = 0 := fun i => by
            simp [C87.partialChart, hc0.fderiv_eq]
          simp [hua0 y hycl hyK, chartTanDeriv, chartNormDeriv, hpc0, hpc1]
    exact MeasureTheory.setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet hrhs_in
  dsimp only [H] at hL_split hadd_rhs ⊢
  rw [hL_split, hgreen, ← MeasureTheory.integral_neg, add_right_comm, hadd_rhs, hc_normal]

private lemma green_of_admissibleSystem_sum {n : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (T1 T2 : α → β → C87.ChartSpace n → ℂ)
    (B : α → β → C87.TangentialSpace (2 * n - 1) → ℂ)
    (hT1 : ∀ a b, MeasureTheory.IntegrableOn (T1 a b) (C87.halfSpaceOpen (2 * n - 1)))
    (hT2 : ∀ a b, MeasureTheory.IntegrableOn (T2 a b) (C87.halfSpaceOpen (2 * n - 1)))
    (hB : ∀ a b, MeasureTheory.Integrable (B a b))
    (heq : ∀ a b, (∫ y in C87.halfSpaceOpen (2 * n - 1), T1 a b y) =
      (∫ y in C87.halfSpaceOpen (2 * n - 1), T2 a b y) +
        ∫ x' : C87.TangentialSpace (2 * n - 1), B a b x') :
    (∫ y in C87.halfSpaceOpen (2 * n - 1), ∑ a : α, ∑ b : β, T1 a b y) =
      (∫ y in C87.halfSpaceOpen (2 * n - 1), ∑ a : α, ∑ b : β, T2 a b y) +
        ∫ x' : C87.TangentialSpace (2 * n - 1), ∑ a : α, ∑ b : β, B a b x' := by
  have h1a : ∀ a, MeasureTheory.IntegrableOn (fun y => ∑ b : β, T1 a b y)
      (C87.halfSpaceOpen (2 * n - 1)) := fun a =>
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ => hT1 a b
  have h2a : ∀ a, MeasureTheory.IntegrableOn (fun y => ∑ b : β, T2 a b y)
      (C87.halfSpaceOpen (2 * n - 1)) := fun a =>
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ => hT2 a b
  have hBa : ∀ a, MeasureTheory.Integrable (fun x' => ∑ b : β, B a b x') := fun a =>
    MeasureTheory.integrable_finsetSum Finset.univ fun b _ => hB a b
  rw [MeasureTheory.integral_finsetSum Finset.univ fun a _ => h1a a,
    MeasureTheory.integral_finsetSum Finset.univ fun a _ => h2a a,
    MeasureTheory.integral_finsetSum Finset.univ fun a _ => hBa a]
  have ha : ∀ a, (∫ y in C87.halfSpaceOpen (2 * n - 1), ∑ b : β, T1 a b y) =
      (∫ y in C87.halfSpaceOpen (2 * n - 1), ∑ b : β, T2 a b y) +
        ∫ x' : C87.TangentialSpace (2 * n - 1), ∑ b : β, B a b x' := by
    intro a
    rw [MeasureTheory.integral_finsetSum Finset.univ fun b _ => hT1 a b,
      MeasureTheory.integral_finsetSum Finset.univ fun b _ => hT2 a b,
      MeasureTheory.integral_finsetSum Finset.univ fun b _ => hB a b, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => heq a b
  rw [Finset.sum_congr rfl fun a _ => ha a, Finset.sum_add_distrib]

private lemma green_hint1 {n p r : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (a : FormIdx n p (r + 1)) (b : FormIdx n p r)
    {fb ua : C87.ChartSpace n → ℂ}
    (hfb : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) fb)
    (hua : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) ua)
    {K' : Set (C87.ChartSpace n)} (hK' : IsCompact K') (hK'U : K' ⊆ sys.Ψ '' O)
    (hsupp : (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → fb y = 0) ∨
      (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → ua y = 0)) :
    MeasureTheory.IntegrableOn (fun y =>
      ((∑ i : Fin (2 * n - 1), chartD1Tan S sys i y a b * chartTanDeriv i fb y) +
        (sys.aFn y : ℂ) * chartS1 n p r a b * chartNormDeriv S.hn fb y +
        chartD1Zero S sys y a b * fb y) * conj (ua y) * (sys.tildeKappa y : ℂ))
      (C87.halfSpaceOpen (2 * n - 1)) := by
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  have hua_conj_ck := ck1_conj (C87.isOpen_halfSpaceOpen _)
    (isOpen_image_of_subset_aux sys hO hO_sub) hua
  have hD1T_cont : ∀ i : Fin (2 * n - 1),
      ContinuousOn (fun y => chartD1Tan S sys i y a b) (sys.Ψ '' O ∩ Hcl) := fun i =>
    ((contDiffOn_chartD1Tan S sys i a b).continuousOn.mono (Set.image_mono hO_sub)).mono
      Set.inter_subset_left
  have haFn_cont : ContinuousOn (fun y => (sys.aFn y : ℂ) * chartS1 n p r a b) (sys.Ψ '' O ∩ Hcl) :=
    (((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).mul
      continuousOn_const).mono (Set.image_mono hO_sub)).mono Set.inter_subset_left
  have hD1Z_cont : ContinuousOn (fun y => chartD1Zero S sys y a b) (sys.Ψ '' O ∩ Hcl) :=
    ((contDiffOn_chartD1Zero S sys a b).continuousOn.mono (Set.image_mono hO_sub)).mono
      Set.inter_subset_left
  have hsuppc : (∀ y ∈ Hcl, y ∉ K' → fb y = 0) ∨
      (∀ y ∈ Hcl, y ∉ K' → conj (ua y) = 0) := by
    rcases hsupp with h0 | h0
    · exact Or.inl h0
    · exact Or.inr fun y hycl hyK => by simp [h0 y hycl hyK]
  have hsum_i : MeasureTheory.IntegrableOn (fun y => ∑ i : Fin (2 * n - 1),
      chartD1Tan S sys i y a b * chartTanDeriv i fb y * conj (ua y) * (sys.tildeKappa y : ℂ)) H :=
    MeasureTheory.integrable_finsetSum Finset.univ fun (i : Fin (2 * n - 1)) _ =>
      integrableOn_halfSpace_partial_ck1 sys hO hO_sub hK' hK'U
        ⟨i.1, by have := i.isLt; omega⟩ (hD1T_cont i) hfb hua_conj_ck hsuppc
  have hnorm := integrableOn_halfSpace_partial_ck1 sys hO hO_sub hK' hK'U
    (C87.chartNormalIdx S.hn) haFn_cont hfb hua_conj_ck hsuppc
  have hzero := integrableOn_halfSpace_ck1 sys hO hO_sub hK' hK'U hD1Z_cont hfb hua_conj_ck hsuppc
  exact ((hsum_i.add hnorm).add hzero).congr_fun (fun y _ => by
    dsimp only [chartTanDeriv, chartNormDeriv]
    simp only [add_mul, Finset.sum_mul]
    rfl) (C87.isOpen_halfSpaceOpen _).measurableSet

private lemma green_hint2 {n p r : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (a : FormIdx n p (r + 1)) (b : FormIdx n p r)
    {fb ua : C87.ChartSpace n → ℂ}
    (hfb : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) fb)
    (hua : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) ua)
    {K' : Set (C87.ChartSpace n)} (hK' : IsCompact K') (hK'U : K' ⊆ sys.Ψ '' O)
    (hsupp : (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → fb y = 0) ∨
      (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → ua y = 0)) :
    MeasureTheory.IntegrableOn (fun y =>
      fb y * conj (
        (∑ i : Fin (2 * n - 1), chartD2Tan S sys (q := r + 1) i y b a * chartTanDeriv i ua y) +
        (sys.aFn y : ℂ) * chartS2 n p (r + 1) b a * chartNormDeriv S.hn ua y +
        chartD2Zero S sys (q := r + 1) y b a * ua y) * (sys.tildeKappa y : ℂ))
      (C87.halfSpaceOpen (2 * n - 1)) := by
  classical
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  have hUa_open : IsOpen (sys.Ψ '' O) := isOpen_image_of_subset_aux sys hO hO_sub
  have hua_conj_ck := ck1_conj (C87.isOpen_halfSpaceOpen _) hUa_open hua
  have hD2T_cont : ∀ i : Fin (2 * n - 1),
      ContinuousOn (fun y => conj (chartD2Tan S sys (q := r + 1) i y b a)) (sys.Ψ '' O ∩ Hcl) := fun i =>
    ((Complex.conjCLE.continuous.comp_continuousOn
      (contDiffOn_chartD2Tan S sys (q := r + 1) i b a).continuousOn).mono
      (Set.image_mono hO_sub)).mono Set.inter_subset_left
  have haFn_cont : ContinuousOn (fun y => (sys.aFn y : ℂ) * conj (chartS2 n p (r + 1) b a))
      (sys.Ψ '' O ∩ Hcl) :=
    (((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).mul
      continuousOn_const).mono (Set.image_mono hO_sub)).mono Set.inter_subset_left
  have hD2Z_cont : ContinuousOn (fun y => conj (chartD2Zero S sys (q := r + 1) y b a))
      (sys.Ψ '' O ∩ Hcl) :=
    ((Complex.conjCLE.continuous.comp_continuousOn
      (contDiffOn_chartD2Zero S sys (q := r + 1) b a).continuousOn).mono
      (Set.image_mono hO_sub)).mono Set.inter_subset_left
  have hsuppc : (∀ y ∈ Hcl, y ∉ K' → conj (ua y) = 0) ∨
      (∀ y ∈ Hcl, y ∉ K' → fb y = 0) := by
    rcases hsupp with h0 | h0
    · exact Or.inr h0
    · exact Or.inl fun y hycl hyK => by simp [h0 y hycl hyK]
  have hsum_i : MeasureTheory.IntegrableOn (fun y => ∑ i : Fin (2 * n - 1),
      conj (chartD2Tan S sys (q := r + 1) i y b a) *
        C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (fun w => conj (ua w)) y *
        fb y * (sys.tildeKappa y : ℂ)) H :=
    MeasureTheory.integrable_finsetSum Finset.univ fun (i : Fin (2 * n - 1)) _ =>
      integrableOn_halfSpace_partial_ck1 sys hO hO_sub hK' hK'U
        ⟨i.1, by have := i.isLt; omega⟩ (hD2T_cont i) hua_conj_ck hfb hsuppc
  have hnorm := integrableOn_halfSpace_partial_ck1 sys hO hO_sub hK' hK'U
    (C87.chartNormalIdx S.hn) haFn_cont hua_conj_ck hfb hsuppc
  have hzero := integrableOn_halfSpace_ck1 sys hO hO_sub hK' hK'U hD2Z_cont hua_conj_ck hfb hsuppc
  refine ((hsum_i.add hnorm).add hzero).congr_fun (fun y hyH => ?_)
    (C87.isOpen_halfSpaceOpen _).measurableSet
  by_cases hyO : y ∈ sys.Ψ '' O
  · have hdiff : DifferentiableAt ℝ ua y :=
      (hua.1.differentiableOn one_ne_zero).differentiableAt
        ((hUa_open.inter (C87.isOpen_halfSpaceOpen _)).mem_nhds ⟨hyO, hyH⟩)
    have hpc : ∀ i : Fin (2 * n),
        C87.partialChart i (fun w => conj (ua w)) y = conj (C87.partialChart i ua y) := fun i =>
      partialChart_conj i ua hdiff
    have h1 : (∑ i : Fin (2 * n - 1),
        conj (chartD2Tan S sys (q := r + 1) i y b a) *
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (fun w => conj (ua w)) y *
          fb y * (sys.tildeKappa y : ℂ)) =
        fb y * (∑ i : Fin (2 * n - 1),
          conj (chartD2Tan S sys (q := r + 1) i y b a) * conj (chartTanDeriv i ua y)) *
          (sys.tildeKappa y : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hpc ⟨i.1, by have := i.isLt; omega⟩]
      dsimp only [chartTanDeriv]
      ring
    have h2 : (sys.aFn y : ℂ) * conj (chartS2 n p (r + 1) b a) *
        C87.partialChart (C87.chartNormalIdx S.hn) (fun w => conj (ua w)) y *
        fb y * (sys.tildeKappa y : ℂ) =
        fb y * ((sys.aFn y : ℂ) * conj (chartS2 n p (r + 1) b a) *
          conj (chartNormDeriv S.hn ua y)) * (sys.tildeKappa y : ℂ) := by
      rw [hpc (C87.chartNormalIdx S.hn)]
      dsimp only [chartNormDeriv]
      ring
    change ((∑ i : Fin (2 * n - 1),
        conj (chartD2Tan S sys (q := r + 1) i y b a) *
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩ (fun w => conj (ua w)) y *
          fb y * (sys.tildeKappa y : ℂ)) +
        (sys.aFn y : ℂ) * conj (chartS2 n p (r + 1) b a) *
          C87.partialChart (C87.chartNormalIdx S.hn) (fun w => conj (ua w)) y *
          fb y * (sys.tildeKappa y : ℂ) +
        conj (chartD2Zero S sys (q := r + 1) y b a) * conj (ua y) *
          fb y * (sys.tildeKappa y : ℂ)) =
      fb y * conj ((∑ i : Fin (2 * n - 1),
          chartD2Tan S sys (q := r + 1) i y b a * chartTanDeriv i ua y) +
        (sys.aFn y : ℂ) * chartS2 n p (r + 1) b a * chartNormDeriv S.hn ua y +
        chartD2Zero S sys (q := r + 1) y b a * ua y) * (sys.tildeKappa y : ℂ)
    simp only [map_add, map_sum, map_mul, Complex.conj_ofReal]
    rw [h1, h2]
    ring
  · have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hyH)
    have hyK : y ∉ K' := fun hm => hyO (hK'U hm)
    rcases hsupp with h0 | h0
    · simp [h0 y hycl hyK]
    · have hloc : ua =ᶠ[𝓝 y] 0 := by
        filter_upwards [((C87.isOpen_halfSpaceOpen _).inter hK'.isClosed.isOpen_compl).mem_nhds
          ⟨hyH, hyK⟩] with w hw
        exact h0 w (le_of_lt (show w.2 < 0 from hw.1)) hw.2
      have hloc_c : (fun w => conj (ua w)) =ᶠ[𝓝 y] 0 := by
        filter_upwards [hloc] with w hw; simp [hw]
      have hpc0 : ∀ i : Fin (2 * n), C87.partialChart i ua y = 0 :=
        fun i => by simp [C87.partialChart, hloc.fderiv_eq]
      have hpc1 : ∀ i : Fin (2 * n), C87.partialChart i (fun w => conj (ua w)) y = 0 :=
        fun i => by simp [C87.partialChart, hloc_c.fderiv_eq]
      simp [h0 y hycl hyK, chartTanDeriv, chartNormDeriv, hpc0, hpc1]

private lemma green_hintBdry_const {n : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (c0 : ℂ) {fb ua : C87.ChartSpace n → ℂ}
    (hfb : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) fb)
    (hua : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) ua)
    {K' : Set (C87.ChartSpace n)} (hK' : IsCompact K') (hK'U : K' ⊆ sys.Ψ '' O)
    (hsupp : (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → fb y = 0) ∨
      (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → ua y = 0)) :
    MeasureTheory.Integrable (fun x' : C87.TangentialSpace (2 * n - 1) =>
      ((sys.aFn (x', 0) : ℂ) * c0) * fb (x', 0) *
        conj (ua (x', 0)) * (sys.tildeKappa (x', 0) : ℂ)) := by
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  have hua_conj_ck : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) (fun y => conj (ua y)) :=
    ck1_conj (C87.isOpen_halfSpaceOpen _) (isOpen_image_of_subset_aux sys hO hO_sub) hua
  have haFn_cont : ContinuousOn (fun y => (sys.aFn y : ℂ) * c0) (sys.Ψ '' O ∩ Hcl) :=
    (((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_aFn.continuousOn).mul
      continuousOn_const).mono (Set.image_mono hO_sub)).mono Set.inter_subset_left
  have hsuppc : (∀ y ∈ Hcl, y ∉ K' → fb y = 0) ∨ (∀ y ∈ Hcl, y ∉ K' → conj (ua y) = 0) := by
    rcases hsupp with h0 | h0
    · exact Or.inl h0
    · exact Or.inr fun y hycl hyK => by simp [h0 y hycl hyK]
  exact integrable_bdry_ck1 sys hO_sub hK' hK'U
    (coeff := fun y => (sys.aFn y : ℂ) * c0) (f := fb) (h := fun y => conj (ua y))
    haFn_cont hfb hua_conj_ck hsuppc

private lemma green_hintBdry {n p r : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    (a : FormIdx n p (r + 1)) (b : FormIdx n p r)
    {fb ua : C87.ChartSpace n → ℂ}
    (hfb : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) fb)
    (hua : C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) ua)
    {K' : Set (C87.ChartSpace n)} (hK' : IsCompact K') (hK'U : K' ⊆ sys.Ψ '' O)
    (hsupp : (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → fb y = 0) ∨
      (∀ y ∈ C87.halfSpaceClosed (2 * n - 1), y ∉ K' → ua y = 0)) :
    MeasureTheory.Integrable (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (sys.aFn (x', 0) : ℂ) * chartS1 n p r a b * fb (x', 0) *
        conj (ua (x', 0)) * (sys.tildeKappa (x', 0) : ℂ)) :=
  (green_hintBdry_const S sys hO hO_sub (chartS1 n p r a b) hfb hua hK' hK'U hsupp).congr
    (Filter.Eventually.of_forall fun _ => by simp only [mul_assoc])

private lemma green_of_admissibleSystem {n p r : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hr : r + 1 ≤ n)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc)
    {v : PQForm n p r} (hv : C83.W9.SmoothUpToBoundaryW9 S.Ω O v)
    {u : PQForm n p (r + 1)} (hu : C83.W9.SmoothUpToBoundaryW9 S.Ω O u)
    (K : Set (Cn n)) (hK : IsCompact K) (hKO : K ⊆ O ∩ closure S.Ω)
    (hsupp : (∀ z ∈ closure S.Ω, z ∉ K → v z = 0) ∨ (∀ z ∈ closure S.Ω, z ∉ K → u z = 0)) :
    S.l2Inner (S.dbar v) u =
      (∫ y in C87.halfSpaceOpen (2 * n - 1),
        (∑ b : FormIdx n p r, C83.W9.tildeCoeff sys v b.1 b.2 y *
          conj (evalChartD2 S sys (chartData S sys p (r + 1))
            (fun a => C83.W9.tildeCoeff sys u a.1 a.2) b y)) * (sys.tildeKappa y : ℂ)) +
      ∫ x' : C87.TangentialSpace (2 * n - 1),
        ∑ a : FormIdx n p (r + 1), ∑ b : FormIdx n p r,
          (sys.aFn (x', 0) : ℂ) * chartS1 n p r a b *
            C83.W9.tildeCoeff sys v b.1 b.2 (x', 0) *
            conj (C83.W9.tildeCoeff sys u a.1 a.2 (x', 0)) *
            (sys.tildeKappa (x', 0) : ℂ) := by
  classical
  let H := C87.halfSpaceOpen (2 * n - 1)
  let Hcl := C87.halfSpaceClosed (2 * n - 1)
  let K' := sys.Ψ '' K
  have hv_supp : (∀ z ∈ closure S.Ω, z ∉ K → v z = 0) →
      ∀ (b : FormIdx n p r), ∀ y ∈ Hcl, y ∉ K' → C83.W9.tildeCoeff sys v b.1 b.2 y = 0 :=
    fun hv0 b => (supp_tildeCoeff_of_compact sys hO_sub hK hKO hv0).2.2 b.1 b.2
  have hu_supp : (∀ z ∈ closure S.Ω, z ∉ K → u z = 0) →
      ∀ (a : FormIdx n p (r + 1)), ∀ y ∈ Hcl, y ∉ K' → C83.W9.tildeCoeff sys u a.1 a.2 y = 0 :=
    fun hu0 a => (supp_tildeCoeff_of_compact sys hO_sub hK hKO hu0).2.2 a.1 a.2
  have hK'_comp : IsCompact K' :=
    hK.image_of_continuousOn ((sys.smooth_Ψ.continuousOn.mono hO_sub).mono fun _ hz => (hKO hz).1)
  have hK'U : K' ⊆ sys.Ψ '' O := Set.image_mono fun _ hz => (hKO hz).1
  have hsupp_ab : ∀ (b : FormIdx n p r) (a : FormIdx n p (r + 1)),
      (∀ y ∈ Hcl, y ∉ K' → C83.W9.tildeCoeff sys v b.1 b.2 y = 0) ∨
      (∀ y ∈ Hcl, y ∉ K' → C83.W9.tildeCoeff sys u a.1 a.2 y = 0) := by
    intro b a
    rcases hsupp with hv0 | hu0
    · exact Or.inl (hv_supp hv0 b)
    · exact Or.inr (hu_supp hu0 a)
  have hfb_ck : ∀ b : FormIdx n p r,
      C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) (C83.W9.tildeCoeff sys v b.1 b.2) := fun b =>
    ckOnHalfSpace_tildeCoeff sys hO hO_sub hv b.1 b.2
  have hua_ck : ∀ a : FormIdx n p (r + 1),
      C83.W9.CkOnHalfSpaceW9 1 (sys.Ψ '' O) (C83.W9.tildeCoeff sys u a.1 a.2) := fun a =>
    ckOnHalfSpace_tildeCoeff sys hO hO_sub hu a.1 a.2
  have hvan_dom : ∀ z ∈ S.Ω, z ∉ O → S.fiberInner z (S.dbar v z) (u z) = 0 := by
    intro z hzΩ hzO
    rcases hsupp with hv0 | hu0
    · have hznotK : z ∉ K := fun hm => hzO (hKO hm).1
      have hloc : v =ᶠ[𝓝 z] 0 := by
        filter_upwards [(S.isOpen_Ω.inter hK.isClosed.isOpen_compl).mem_nhds ⟨hzΩ, hznotK⟩] with w hw
        exact hv0 w (subset_closure hw.1) hw.2
      have hd0 : S.dbar v z = 0 := by
        rw [S.dbar_eq_dbarCoord_of_mem_open v hzΩ]
        apply FormFiber.ext; intro I J
        simp only [C87.dbarCoord]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
        have hfc : PQForm.coeff v I (J.erase k.1 k.2) =ᶠ[𝓝 z] 0 := by
          filter_upwards [hloc] with w hw; simp [PQForm.coeff, hw]
        simp [dzbar, dzbarDir, hfc.fderiv_eq]
      rw [hd0]
      simp [C83.W9.Setting.fiberInner]
    · have hu_z : u z = 0 := hu0 z (subset_closure hzΩ) (fun hm => hzO (hKO hm).1)
      rw [hu_z]
      simp [C83.W9.Setting.fiberInner]
  have hvan_img : ∀ y ∈ H, y ∉ sys.Ψ '' O →
      (∑ a : FormIdx n p (r + 1), C83.W9.tildeCoeff sys (S.dbar v) a.1 a.2 y *
        conj (C83.W9.tildeCoeff sys u a.1 a.2 y)) * (sys.tildeKappa y : ℂ) = 0 := by
    intro y hyH hyO
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · have hz_mem : sys.Ψinv y ∈ sys.Uc ∩ S.Ω := by
        have h1 : y ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
          rw [sys.image_inter_Ω]; exact ⟨hyUc, hyH⟩
        rcases h1 with ⟨z, ⟨hzΩ, hzUc⟩, rfl⟩
        rw [sys.left_inv z hzUc]
        exact ⟨hzUc, hzΩ⟩
      have hnotO : sys.Ψinv y ∉ O := fun hm => hyO ⟨sys.Ψinv y, hm, sys.right_inv hyUc⟩
      have hfib := hvan_dom (sys.Ψinv y) hz_mem.2 hnotO
      rw [sys.fiberInner_eq_orthoInner (S.dbar v) u hz_mem.1, C87.orthoInner] at hfib
      have hsum0 : (∑ a : FormIdx n p (r + 1), C83.W9.tildeCoeff sys (S.dbar v) a.1 a.2 y *
          conj (C83.W9.tildeCoeff sys u a.1 a.2 y)) = 0 := by
        rw [Fintype.sum_prod_type]
        simpa [C83.W9.tildeCoeff, hyUc, le_of_lt (show y.2 < 0 from hyH),
          C83.W9.AdmissibleSystem.formCoeff, C83.W9.AdmissibleSystem.coeffIJ,
          C87.formFrameCoeffIJ] using hfib
      rw [hsum0, zero_mul]
    · simp [C83.W9.tildeCoeff, hyUc]
  have hL_pull := l2Inner_pullback_chart S sys hO hO_sub (S.dbar v) u hvan_dom hvan_img
  let term1 (a : FormIdx n p (r + 1)) (b : FormIdx n p r) (y : C87.ChartSpace n) : ℂ :=
    ((∑ i : Fin (2 * n - 1), chartD1Tan S sys i y a b *
        chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys v b.1 b.2 y') y) +
      (sys.aFn y : ℂ) * chartS1 n p r a b *
        chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys v b.1 b.2 y') y +
      chartD1Zero S sys y a b * C83.W9.tildeCoeff sys v b.1 b.2 y) *
      conj (C83.W9.tildeCoeff sys u a.1 a.2 y) * (sys.tildeKappa y : ℂ)
  let term2 (b : FormIdx n p r) (a : FormIdx n p (r + 1)) (y : C87.ChartSpace n) : ℂ :=
    C83.W9.tildeCoeff sys v b.1 b.2 y *
      conj ((∑ i : Fin (2 * n - 1), chartD2Tan S sys (q := r + 1) i y b a *
          chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u a.1 a.2 y') y) +
        (sys.aFn y : ℂ) * chartS2 n p (r + 1) b a *
          chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 a.2 y') y +
        chartD2Zero S sys (q := r + 1) y b a * C83.W9.tildeCoeff sys u a.1 a.2 y) *
      (sys.tildeKappa y : ℂ)
  have hcongr_L : (∫ y in H,
        (∑ a : FormIdx n p (r + 1), C83.W9.tildeCoeff sys (S.dbar v) a.1 a.2 y *
          conj (C83.W9.tildeCoeff sys u a.1 a.2 y)) * (sys.tildeKappa y : ℂ)) =
      ∫ y in H, ∑ a : FormIdx n p (r + 1), ∑ b : FormIdx n p r, term1 a b y := by
    refine MeasureTheory.setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet fun y hyH => ?_
    by_cases hyO : y ∈ sys.Ψ '' O
    · have hy_img : y ∈ sys.Ψ '' (O ∩ S.Ω) := by
        rcases hyO with ⟨z, hzO, rfl⟩
        have hr : S.r z < 0 := by
          change (sys.Ψ z).2 < 0 at hyH
          rwa [sys.last_eq_r z (hO_sub hzO)] at hyH
        exact ⟨z, ⟨hzO, (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hO_sub hzO))).mpr hr⟩, rfl⟩
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [evalChartD1_eq_tildeCoeff_dbar_on S sys hp (by omega) hO hO_sub hv hy_img a]
      dsimp only [evalChartD1, chartData, term1]
      change (((sys.aFn y : ℂ) * ∑ b : FormIdx n p r, chartS1 n p r a b *
          chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys v b.1 b.2 y') y) +
        ∑ i : Fin (2 * n - 1), ∑ b : FormIdx n p r, chartD1Tan S sys i y a b *
          chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys v b.1 b.2 y') y +
        ∑ b : FormIdx n p r, chartD1Zero S sys y a b * C83.W9.tildeCoeff sys v b.1 b.2 y) *
        conj (C83.W9.tildeCoeff sys u a.1 a.2 y) * (sys.tildeKappa y : ℂ) = _
      rw [Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      simp_rw [← Finset.sum_add_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    · have hycl : y ∈ Hcl := le_of_lt (show y.2 < 0 from hyH)
      have hyK : y ∉ K' := fun hm => hyO (hK'U hm)
      rw [hvan_img y hyH hyO]
      symm
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      rcases hsupp_ab b a with hfb0 | hua0
      · have hloc : C83.W9.tildeCoeff sys v b.1 b.2 =ᶠ[𝓝 y] 0 := by
          filter_upwards [((C87.isOpen_halfSpaceOpen _).inter hK'_comp.isClosed.isOpen_compl).mem_nhds
            ⟨hyH, hyK⟩] with w hw
          exact hfb0 w (le_of_lt (show w.2 < 0 from hw.1)) hw.2
        have hpc0 : ∀ i : Fin (2 * n), C87.partialChart i (C83.W9.tildeCoeff sys v b.1 b.2) y = 0 :=
          fun i => by simp [C87.partialChart, hloc.fderiv_eq]
        simp [term1, hfb0 y hycl hyK, chartTanDeriv, chartNormDeriv, hpc0]
      · simp [term1, hua0 y hycl hyK]
  have hcongr_R : (∫ y in H,
        (∑ b : FormIdx n p r, C83.W9.tildeCoeff sys v b.1 b.2 y *
          conj (evalChartD2 S sys (chartData S sys p (r + 1))
            (fun a => C83.W9.tildeCoeff sys u a.1 a.2) b y)) * (sys.tildeKappa y : ℂ)) =
      ∫ y in H, ∑ a : FormIdx n p (r + 1), ∑ b : FormIdx n p r, term2 b a y := by
    refine MeasureTheory.setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet fun y _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hev : evalChartD2 S sys (chartData S sys p (r + 1))
        (fun a => C83.W9.tildeCoeff sys u a.1 a.2) b y =
        (sys.aFn y : ℂ) * (∑ a : FormIdx n p (r + 1), chartS2 n p (r + 1) b a *
            chartNormDeriv S.hn (fun y' => C83.W9.tildeCoeff sys u a.1 a.2 y') y) +
          (∑ i : Fin (2 * n - 1), ∑ a : FormIdx n p (r + 1), chartD2Tan S sys (q := r + 1) i y b a *
            chartTanDeriv i (fun y' => C83.W9.tildeCoeff sys u a.1 a.2 y') y) +
          ∑ a : FormIdx n p (r + 1), chartD2Zero S sys (q := r + 1) y b a *
            C83.W9.tildeCoeff sys u a.1 a.2 y := rfl
    rw [hev, Finset.mul_sum, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    simp_rw [← Finset.sum_add_distrib]
    rw [map_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [term2]
    rw [mul_assoc (sys.aFn y : ℂ), add_comm ((sys.aFn y : ℂ) * _)]
  have hint1 : ∀ a b, MeasureTheory.IntegrableOn (term1 a b) H := fun a b =>
    green_hint1 S sys hO hO_sub a b (hfb_ck b) (hua_ck a) hK'_comp hK'U (hsupp_ab b a)
  have hint2 : ∀ b a, MeasureTheory.IntegrableOn (term2 b a) H := fun b a =>
    green_hint2 S sys hO hO_sub a b (hfb_ck b) (hua_ck a) hK'_comp hK'U (hsupp_ab b a)
  have hint_bdry : ∀ a b, MeasureTheory.Integrable (fun x' : C87.TangentialSpace (2 * n - 1) =>
      (sys.aFn (x', 0) : ℂ) * chartS1 n p r a b * C83.W9.tildeCoeff sys v b.1 b.2 (x', 0) *
        conj (C83.W9.tildeCoeff sys u a.1 a.2 (x', 0)) * (sys.tildeKappa (x', 0) : ℂ)) := fun a b =>
    green_hintBdry S sys hO hO_sub a b (hfb_ck b) (hua_ck a) hK'_comp hK'U (hsupp_ab b a)
  rw [hL_pull, hcongr_L, hcongr_R]
  dsimp only [H] at hint1 hint2 ⊢
  exact green_of_admissibleSystem_sum term1 (fun a b y => term2 b a y)
    (fun a b x' => (sys.aFn (x', 0) : ℂ) * chartS1 n p r a b *
      C83.W9.tildeCoeff sys v b.1 b.2 (x', 0) *
      conj (C83.W9.tildeCoeff sys u a.1 a.2 (x', 0)) * (sys.tildeKappa (x', 0) : ℂ))
    hint1 (fun a b => hint2 b a) hint_bdry fun a b =>
      green_of_admissibleSystem_scalar S sys hO hO_sub a b (hfb_ck b) (hua_ck a)
        hK'_comp hK'U (hsupp_ab b a)

private lemma contDiffOn_vartheta_of_tH {n p q : ℕ} (S : C83.W9.Setting n)
    {tH : PQForm n p q} (htH_cd : ContDiffOn ℝ ∞ tH S.Ω) :
    ContDiffOn ℝ ∞ (fun z => (FormFiber.ofCoeff fun I K =>
      -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z : FormFiber n p (q - 1))) S.Ω := by
  rw [show ContDiffOn ℝ ∞ _ S.Ω ↔ ∀ IK : FormIdx n p (q - 1), ContDiffOn ℝ ∞ _ S.Ω from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  rintro ⟨I, K⟩
  have hcd_k : ∀ k : Fin n, ContDiffOn ℝ ∞ (dz k (PQForm.prependBar tH I k K)) S.Ω := by
    intro k
    have hp_cd : ContDiffOn ℝ ∞ (PQForm.prependBar tH I k K) S.Ω := by
      cases q with
      | zero =>
        change ContDiffOn ℝ ∞ (fun _ => (0 : ℂ)) S.Ω
        exact contDiffOn_const
      | succ r => exact contDiffOn_prependBar htH_cd I k K
    have hfd := hp_cd.fderiv_of_isOpen S.isOpen_Ω (m := ∞) (by simp)
    change ContDiffOn ℝ ∞ (fun z => (1 / 2 : ℂ) *
      (fderiv ℝ (PQForm.prependBar tH I k K) z (Cn.e k) -
        Complex.I * fderiv ℝ (PQForm.prependBar tH I k K) z (Complex.I • Cn.e k))) S.Ω
    exact contDiffOn_const.mul
      ((hfd.clm_apply contDiffOn_const).sub (contDiffOn_const.mul (hfd.clm_apply contDiffOn_const)))
  change ContDiffOn ℝ ∞ (fun z => FormFiber.coeff ((FormFiber.ofCoeff fun I' K' =>
    -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I' k K') z :
      FormFiber n p (q - 1))) I K) S.Ω
  have hcoeff_eq : (fun z => FormFiber.coeff ((FormFiber.ofCoeff fun I' K' =>
      -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I' k K') z :
        FormFiber n p (q - 1))) I K) =
      fun z => -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH I k K) z := by
    funext z; simp
  rw [hcoeff_eq]
  exact contDiffOn_const.mul (ContDiffOn.sum fun k _ => hcd_k k)

private lemma contDiffOn_metricSharp_dom {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u S.Ω) :
    ContDiffOn ℝ ∞ (fun z => (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z)) S.Ω := by
  have hκ := Complex.ofRealCLM.contDiff.comp_contDiffOn (S.contDiffOn_kappa.mono S.sub_Nhd)
  have hsharp : ContDiffOn ℝ ∞ (fun z => C83.W9.metricSharp (S.G z) (u z)) S.Ω := by
    change ContDiffOn ℝ ∞ (fun z => C87.exteriorMap ((S.G z)⁻¹).transpose ((S.G z)⁻¹) (u z)) S.Ω
    exact contDiffOn_exteriorMap
      (fun i j => (S.contDiffOn_inv_G j i).mono S.sub_Nhd)
      (fun i j => (S.contDiffOn_inv_G i j).mono S.sub_Nhd) hu
  exact hκ.smul hsharp

private lemma contDiffOn_metricFlat_dom {n p r : ℕ} (S : C83.W9.Setting n)
    {F : PQForm n p r} (hF : ContDiffOn ℝ ∞ F S.Ω) :
    ContDiffOn ℝ ∞ (fun z => ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) (F z)) S.Ω := by
  have hκ_inv : ContDiffOn ℝ ∞ (fun z => ((S.kappa z)⁻¹ : ℂ)) S.Ω :=
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.contDiffOn_kappa.mono S.sub_Nhd)).inv
      fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.sub_Nhd hz)).ne'
  have hflat : ContDiffOn ℝ ∞ (fun z => C83.W9.metricFlat (S.G z) (F z)) S.Ω := by
    have hGT : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z).transpose i j) S.Ω := fun i j =>
      (S.smooth_G j i).mono S.sub_Nhd
    have hG : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => S.G z i j) S.Ω := fun i j =>
      (S.smooth_G i j).mono S.sub_Nhd
    change ContDiffOn ℝ ∞ (fun z => C87.exteriorMap (S.G z).transpose (S.G z) (F z)) S.Ω
    exact contDiffOn_exteriorMap hGT hG hF
  exact hκ_inv.smul hflat

private lemma vartheta_eq_of_mem_open {n p q : ℕ} (S : C83.W9.Setting n)
    (u : PQForm n p q) {z : Cn n} (hz : z ∈ S.Ω) :
    S.vartheta u z =
      ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z)
        (FormFiber.ofCoeff fun I K =>
          -koszulSign p * ∑ k : Fin n,
            dz k (PQForm.prependBar
              (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u w)) I k K) z) := by
  unfold C83.W9.Setting.vartheta
  refine congrArg (((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) ·) ?_
  refine congrArg FormFiber.ofCoeff ?_
  funext I K
  refine congrArg (-koszulSign p * ·) ?_
  exact Finset.sum_congr rfl fun k _ => C83.W9.dzLim_eq_of_mem_open S.isOpen_Ω k _ hz

private lemma vartheta_contDiffOn {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu : ContDiffOn ℝ ∞ u S.Ω) :
    ContDiffOn ℝ ∞ (S.vartheta u) S.Ω := by
  have htH_cd : ContDiffOn ℝ ∞
      (fun z => (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z)) S.Ω :=
    contDiffOn_metricSharp_dom S hu
  have hF_cd := contDiffOn_vartheta_of_tH S htH_cd
  have hres := contDiffOn_metricFlat_dom S hF_cd
  exact hres.congr fun z hz => vartheta_eq_of_mem_open S u hz

private lemma evalChartD2_eq_tildeCoeff_vartheta {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq : q ≤ n)
    {u : PQForm n p q} (hu : C83.W9.SmoothOnClosureW9 S.Ω u)
    {y : C87.ChartSpace n} (hy : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω)) (b : FormIdx n p (q - 1)) :
    C83.W9.tildeCoeff sys (S.vartheta u) b.1 b.2 y =
      evalChartD2 S sys (chartData S sys p q) (fun a => C83.W9.tildeCoeff sys u a.1 a.2) b y := by
  classical
  cases q with
  | zero =>
    have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono Set.inter_subset_left hy
    have hy_Ω : y ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
      rcases hy with ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz.2, hz.1⟩, rfl⟩
    rw [sys.image_inter_Ω] at hy_Ω
    rw [S.vartheta_zero_deg u]
    simp [C83.W9.tildeCoeff, hy_Uc, le_of_lt (show y.2 < 0 from hy_Ω.2),
      C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff,
      evalChartD2, chartData, chartS2, chartD2Tan, chartD2Zero]
  | succ r =>
    let O := sys.Uc ∩ S.Ω
    let U := sys.Ψ '' O
    have hO_open : IsOpen O := sys.isOpen_Uc.inter S.isOpen_Ω
    have hO_sub : O ⊆ sys.Uc := Set.inter_subset_left
    have hU_open : IsOpen U := isOpen_image_of_subset_aux sys hO_open hO_sub
    have hU_sub : U ⊆ sys.Ψ '' sys.Uc := Set.image_mono hO_sub
    have hu_cd : ContDiffOn ℝ ∞ u S.Ω := by
      have hcd := hu.contDiffOn_inter
      rwa [Set.univ_inter] at hcd
    have hvartheta_cd : ContDiffOn ℝ ∞ (S.vartheta u) O :=
      (vartheta_contDiffOn S hu_cd).mono Set.inter_subset_right
    have hF1_cd : ContDiffOn ℝ ∞
        (fun y' => C83.W9.tildeCoeff sys (S.vartheta u) b.1 b.2 y' * (sys.tildeKappa y' : ℂ)) U := by
      have hco : ContDiffOn ℝ ∞ (fun y' => sys.coeffIJ (S.vartheta u) b.1 b.2 (sys.Ψinv y')) U :=
        (contDiffOn_coeffIJ sys hO_sub hvartheta_cd b.1 b.2).comp
          (sys.smooth_Ψinv.mono hU_sub)
          (fun y' hy' => by rcases hy' with ⟨z, hz, rfl⟩; rw [sys.left_inv z (hO_sub hz)]; exact hz)
      have htilde1 : ContDiffOn ℝ ∞ (C83.W9.tildeCoeff sys (S.vartheta u) b.1 b.2) U := by
        refine hco.congr fun y' hy' => ?_
        have hyUc : y' ∈ sys.Ψ '' sys.Uc := hU_sub hy'
        have hyΩ : y' ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
          rcases hy' with ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz.2, hz.1⟩, rfl⟩
        rw [sys.image_inter_Ω] at hyΩ
        simp [C83.W9.tildeCoeff, hyUc, le_of_lt (show y'.2 < 0 from hyΩ.2)]
      exact htilde1.mul
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hU_sub)
    have htilde_u_cd : ∀ a : FormIdx n p (r + 1),
        ContDiffOn ℝ ∞ (fun y' => C83.W9.tildeCoeff sys u a.1 a.2 y') U := by
      intro a
      have huO : ContDiffOn ℝ ∞ u O := hu_cd.mono Set.inter_subset_right
      have hco : ContDiffOn ℝ ∞ (fun y' => sys.coeffIJ u a.1 a.2 (sys.Ψinv y')) U :=
        (contDiffOn_coeffIJ sys hO_sub huO a.1 a.2).comp
          (sys.smooth_Ψinv.mono hU_sub)
          (fun y' hy' => by rcases hy' with ⟨z, hz, rfl⟩; rw [sys.left_inv z (hO_sub hz)]; exact hz)
      refine hco.congr fun y' hy' => ?_
      have hyUc : y' ∈ sys.Ψ '' sys.Uc := hU_sub hy'
      have hyΩ : y' ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
        rcases hy' with ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz.2, hz.1⟩, rfl⟩
      rw [sys.image_inter_Ω] at hyΩ
      simp [C83.W9.tildeCoeff, hyUc, le_of_lt (show y'.2 < 0 from hyΩ.2)]
    have hF2_cd : ContDiffOn ℝ ∞
        (fun y' => evalChartD2 S sys (chartData S sys p (r + 1))
          (fun a => C83.W9.tildeCoeff sys u a.1 a.2) b y' * (sys.tildeKappa y' : ℂ)) U := by
      have haFn : ContDiffOn ℝ ∞ (fun y' => (sys.aFn y' : ℂ)) U :=
        (Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_aFn).mono hU_sub
      have hnorm : ContDiffOn ℝ ∞ (fun y' => (chartS2 n p (r + 1)).mulVec
          (fun a => chartNormDeriv S.hn (fun w => C83.W9.tildeCoeff sys u a.1 a.2 w) y') b) U :=
        ContDiffOn.sum fun a _ => contDiffOn_const.mul
          (contDiffOn_partialChart hU_open (htilde_u_cd a) (C87.chartNormalIdx S.hn))
      have htan : ContDiffOn ℝ ∞ (fun y' => ∑ i : Fin (2 * n - 1),
          (chartD2Tan S sys (q := r + 1) i y').mulVec
            (fun a => chartTanDeriv i (fun w => C83.W9.tildeCoeff sys u a.1 a.2 w) y') b) U :=
        ContDiffOn.sum fun i _ => ContDiffOn.sum fun a _ =>
          ((contDiffOn_chartD2Tan S sys (q := r + 1) i b a).mono hU_sub).mul
            (contDiffOn_partialChart hU_open (htilde_u_cd a) ⟨i.1, by have := i.isLt; omega⟩)
      have hzero : ContDiffOn ℝ ∞ (fun y' => (chartD2Zero S sys (q := r + 1) y').mulVec
          (fun a => C83.W9.tildeCoeff sys u a.1 a.2 y') b) U :=
        ContDiffOn.sum fun a _ =>
          ((contDiffOn_chartD2Zero S sys (q := r + 1) b a).mono hU_sub).mul (htilde_u_cd a)
      have hev : ContDiffOn ℝ ∞ (fun y' => evalChartD2 S sys (chartData S sys p (r + 1))
          (fun a => C83.W9.tildeCoeff sys u a.1 a.2) b y') U :=
        ((haFn.mul hnorm).add htan).add hzero
      exact hev.mul
        ((Complex.ofRealCLM.contDiff.comp_contDiffOn sys.contDiffOn_tildeKappa).mono hU_sub)
    have hEqOn : Set.EqOn
        (fun y' => C83.W9.tildeCoeff sys (S.vartheta u) b.1 b.2 y' * (sys.tildeKappa y' : ℂ))
        (fun y' => evalChartD2 S sys (chartData S sys p (r + 1))
          (fun a => C83.W9.tildeCoeff sys u a.1 a.2) b y' * (sys.tildeKappa y' : ℂ)) U := by
      refine Catlin.Standard.Calculus.FundamentalLemma.eqOn_of_setIntegral_contDiff_mul_conj_eq
        (μ := MeasureTheory.volume) hU_open hF1_cd.continuousOn hF2_cd.continuousOn
        fun φ hφ_cd hφ_cs hφ_ts => ?_
      let K_c : Set (Cn n) := sys.Ψinv '' tsupport φ
      have hKc_comp : IsCompact K_c :=
        hφ_cs.isCompact.image_of_continuousOn
          ((sys.smooth_Ψinv.continuousOn.mono hU_sub).mono hφ_ts)
      have hKc_sub : K_c ⊆ O := by
        rintro _ ⟨y', hy', rfl⟩
        rcases hφ_ts hy' with ⟨z, hz, rfl⟩
        rw [sys.left_inv z (hO_sub hz)]
        exact hz
      let v : PQForm n p r := fun z =>
        if z ∈ O then sys.ofCoeff (PQForm.ofCoeff fun I' K' _ =>
          if I' = b.1 ∧ K' = b.2 then φ (sys.Ψ z) else 0) z else 0
      have hv_zero_outside : ∀ z ∉ K_c, v z = 0 := by
        intro z hz
        by_cases hzO : z ∈ O
        · have hnot_ts : sys.Ψ z ∉ tsupport φ := fun hm =>
            hz ⟨sys.Ψ z, hm, sys.left_inv z (hO_sub hzO)⟩
          have hφ0 : φ (sys.Ψ z) = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
          have hof0 : (FormFiber.ofCoeff fun I' K' =>
              if I' = b.1 ∧ K' = b.2 then φ (sys.Ψ z) else (0 : ℂ) : FormFiber n p r) = 0 := by
            apply FormFiber.ext; intro I' K'; simp [hφ0]
          dsimp only [v]
          rw [ite_eq_left hzO]
          change C87.ofFrameCoeff (fun a => sys.L a z)
            ((PQForm.ofCoeff fun I' K' _ =>
              if I' = b.1 ∧ K' = b.2 then φ (sys.Ψ z) else (0 : ℂ)) z) = 0
          have hpq0 : (PQForm.ofCoeff fun I' K' (_ : Cn n) =>
              if I' = b.1 ∧ K' = b.2 then φ (sys.Ψ z) else (0 : ℂ)) z = 0 := hof0
          rw [hpq0, C87.ofFrameCoeff]
          apply FormFiber.ext; intro I' K'
          simp [C87.exteriorMap]
        · simp [v, hzO]
      have hv_cd : ContDiff ℝ ∞ v := by
        have hvc : ContDiffOn ℝ ∞ (fun z => sys.ofCoeff (PQForm.ofCoeff fun I' K' _ =>
            if I' = b.1 ∧ K' = b.2 then φ (sys.Ψ z) else 0) z) O := by
          have hc : ContDiffOn ℝ ∞ (PQForm.ofCoeff fun I' K' z =>
              if I' = b.1 ∧ K' = b.2 then φ (sys.Ψ z) else 0) O := by
            rw [show ContDiffOn ℝ ∞ _ O ↔ ∀ IK : FormIdx n p r, ContDiffOn ℝ ∞ _ O from
              contDiffOn_piLp (𝕜 := ℝ) 2]
            rintro ⟨I', K'⟩
            by_cases hIK : I' = b.1 ∧ K' = b.2
            · simp only [PQForm.ofCoeff, hIK]
              exact hφ_cd.comp_contDiffOn (sys.smooth_Ψ.mono hO_sub)
            · simp only [PQForm.ofCoeff, hIK, ↓reduceIte]
              exact contDiffOn_const
          exact contDiffOn_ofCoeff sys hO_sub hc
        rw [contDiff_iff_contDiffAt]; intro z
        by_cases hzO : z ∈ O
        · exact (hvc.congr fun w hw => by simp [v, hw]).contDiffAt (hO_open.mem_nhds hzO)
        · have hzK : z ∉ K_c := fun hm => hzO (hKc_sub hm)
          have hloc : v =ᶠ[𝓝 z] 0 := by
            filter_upwards [hKc_comp.isClosed.isOpen_compl.mem_nhds hzK] with w hw
            exact hv_zero_outside w hw
          exact contDiffAt_const.congr_of_eventuallyEq hloc
      have hv_cs : HasCompactSupport v :=
        HasCompactSupport.of_support_subset_isCompact hKc_comp fun z hz => by
          by_contra hnot; exact hz (hv_zero_outside z hnot)
      have hv_ts : tsupport v ⊆ S.Ω :=
        (closure_minimal (fun z hz => by by_contra hnot; exact hz (hv_zero_outside z hnot))
          hKc_comp.isClosed).trans (hKc_sub.trans Set.inter_subset_right)
      have hibp := interior_ibp S (by omega : 1 ≤ r + 1) hu_cd hv_cd hv_cs hv_ts
      have hv_smooth_cl : C83.W9.SmoothUpToBoundaryW9 S.Ω O v := by
        intro k
        refine ⟨hv_cd.contDiffOn.of_le (by simp), hv_cd.continuous.continuousOn, fun m hm1 hmk => ?_⟩
        refine ⟨iteratedFDeriv ℝ m v, (hv_cd.continuous_iteratedFDeriv (by simp)).continuousOn,
          fun x _ => rfl⟩
      have hu_sm : C83.W9.SmoothUpToBoundaryW9 S.Ω O u :=
        C83.W9.SmoothUpToBoundaryW9.mono_open hu (Set.subset_univ _)
      have hKc_cl : K_c ⊆ O ∩ closure S.Ω := fun z hz => ⟨hKc_sub hz, subset_closure (hKc_sub hz).2⟩
      have hgreen := green_of_admissibleSystem S sys hp hq hO_open hO_sub hv_smooth_cl hu_sm
        K_c hKc_comp hKc_cl (Or.inl fun z _ hzK => hv_zero_outside z hzK)
      have hv_tilde : ∀ (c : FormIdx n p r) (y' : C87.ChartSpace n),
          C83.W9.tildeCoeff sys v c.1 c.2 y' =
            if y' ∈ U ∧ c = b then φ y' else 0 := by
        intro c y'
        by_cases hy' : y' ∈ U
        · have hyUc : y' ∈ sys.Ψ '' sys.Uc := hU_sub hy'
          have hyΩ : y' ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := by
            rcases hy' with ⟨z, hz, rfl⟩; exact ⟨z, ⟨hz.2, hz.1⟩, rfl⟩
          rw [sys.image_inter_Ω] at hyΩ
          have hz_O : sys.Ψinv y' ∈ O := by
            rcases hy' with ⟨z, hz, rfl⟩; rw [sys.left_inv z (hO_sub hz)]; exact hz
          have hdet := (sys.orthonormal_L (hO_sub hz_O)).det_frameMatrix_ne_zero
          have hc_eq : sys.coeffIJ v c.1 c.2 (sys.Ψinv y') =
              if c = b then φ y' else 0 := by
            change (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y')) (v (sys.Ψinv y'))).coeff c.1 c.2 = _
            dsimp only [v]
            rw [ite_eq_left hz_O]
            change (C87.frameCoeff (fun a => sys.L a (sys.Ψinv y'))
              (C87.ofFrameCoeff (fun a => sys.L a (sys.Ψinv y')) _)).coeff c.1 c.2 = _
            rw [C87.frameCoeff_ofFrameCoeff hdet]
            change (if c.1 = b.1 ∧ c.2 = b.2 then φ (sys.Ψ (sys.Ψinv y')) else 0) =
              if c = b then φ y' else 0
            rw [sys.right_inv hyUc]
            by_cases hcb : c = b
            · subst hcb; simp
            · have hnot : ¬ (c.1 = b.1 ∧ c.2 = b.2) := fun ⟨h1, h2⟩ =>
                hcb (Prod.ext h1 h2)
              simp [hcb, hnot]
          simp only [C83.W9.tildeCoeff, hyUc, le_of_lt (show y'.2 < 0 from hyΩ.2), and_self,
            ↓reduceIte, hc_eq, hy', true_and]
        · have h0 : C83.W9.tildeCoeff sys v c.1 c.2 y' = 0 := by
            by_cases hyUc : y' ∈ sys.Ψ '' sys.Uc
            · by_cases hy_le : y'.2 ≤ 0
              · have hzUc : sys.Ψinv y' ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
                have hznotO : sys.Ψinv y' ∉ O := fun hm => hy' ⟨sys.Ψinv y', hm, sys.right_inv hyUc⟩
                simp [C83.W9.tildeCoeff, hyUc, hy_le, v, hznotO,
                  C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff]
              · simp [C83.W9.tildeCoeff, hyUc, hy_le]
            · simp [C83.W9.tildeCoeff, hyUc]
          rw [h0]; simp [hy']
      have hbdry0 : (∫ x' : C87.TangentialSpace (2 * n - 1),
          ∑ a : FormIdx n p (r + 1), ∑ c : FormIdx n p r,
            (sys.aFn (x', 0) : ℂ) * chartS1 n p r a c *
              C83.W9.tildeCoeff sys v c.1 c.2 (x', 0) *
              conj (C83.W9.tildeCoeff sys u a.1 a.2 (x', 0)) *
              (sys.tildeKappa (x', 0) : ℂ)) = 0 := by
        have hzero : ∀ x' : C87.TangentialSpace (2 * n - 1),
            (∑ a : FormIdx n p (r + 1), ∑ c : FormIdx n p r,
              (sys.aFn (x', 0) : ℂ) * chartS1 n p r a c *
                C83.W9.tildeCoeff sys v c.1 c.2 (x', 0) *
                conj (C83.W9.tildeCoeff sys u a.1 a.2 (x', 0)) *
                (sys.tildeKappa (x', 0) : ℂ)) = 0 := by
          intro x'
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun c _ => ?_
          have hnotU : (x', (0 : ℝ)) ∉ U := by
            rintro ⟨z, hz, heq⟩
            have hr : S.r z < 0 := (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hz.1)).mp hz.2
            have hz0 : (sys.Ψ z).2 = 0 := congrArg Prod.snd heq
            rw [sys.last_eq_r z hz.1] at hz0
            linarith
          simp [hv_tilde c (x', 0), hnotU]
        simp [hzero]
      have hR_pull := l2Inner_pullback_chart S sys hO_open hO_sub v (S.vartheta u)
        (fun z hzΩ hzO => by
          have hznotK : z ∉ K_c := fun hm => hzO (hKc_sub hm)
          rw [hv_zero_outside z hznotK]
          simp [C83.W9.Setting.fiberInner])
        (fun y' _ hyO => by
          have hnotU : y' ∉ U := hyO
          have hsum0 : (∑ c : FormIdx n p r, C83.W9.tildeCoeff sys v c.1 c.2 y' *
              conj (C83.W9.tildeCoeff sys (S.vartheta u) c.1 c.2 y')) = 0 :=
            Finset.sum_eq_zero fun c _ => by simp [hv_tilde c y', hnotU]
          rw [hsum0, zero_mul])
      have h1 : (∫ y' in U, φ y' * conj (C83.W9.tildeCoeff sys (S.vartheta u) b.1 b.2 y' *
            (sys.tildeKappa y' : ℂ))) =
          ∫ y' in U, φ y' * conj (evalChartD2 S sys (chartData S sys p (r + 1))
            (fun a => C83.W9.tildeCoeff sys u a.1 a.2) b y' * (sys.tildeKappa y' : ℂ)) := by
        have hv_eq_int : ∀ (G : FormIdx n p r → C87.ChartSpace n → ℂ),
            (∫ y' in C87.halfSpaceOpen (2 * n - 1),
              (∑ c : FormIdx n p r, C83.W9.tildeCoeff sys v c.1 c.2 y' *
                conj (G c y')) * (sys.tildeKappa y' : ℂ)) =
            ∫ y' in U, φ y' * conj (G b y' * (sys.tildeKappa y' : ℂ)) := by
          intro G
          have hHU : U ⊆ C87.halfSpaceOpen (2 * n - 1) := by
            rintro y' ⟨z, hz, rfl⟩
            change (sys.Ψ z).2 < 0
            rw [sys.last_eq_r z hz.1]
            exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hz.1)).mp hz.2
          rw [← MeasureTheory.integral_indicator (C87.isOpen_halfSpaceOpen _).measurableSet,
            ← MeasureTheory.integral_indicator hU_open.measurableSet]
          congr 1; funext y'
          by_cases hy' : y' ∈ U
          · have hyH : y' ∈ C87.halfSpaceOpen (2 * n - 1) := hHU hy'
            simp only [Set.indicator_of_mem hyH, Set.indicator_of_mem hy']
            have hsum_b : (∑ c : FormIdx n p r, C83.W9.tildeCoeff sys v c.1 c.2 y' * conj (G c y')) =
                φ y' * conj (G b y') := by
              trans C83.W9.tildeCoeff sys v b.1 b.2 y' * conj (G b y')
              · exact Finset.sum_eq_single b (fun c _ hc => by simp [hv_tilde c y', hc])
                  (fun h => absurd (Finset.mem_univ b) h)
              · simp [hv_tilde b y', hy']
            rw [hsum_b, map_mul, Complex.conj_ofReal]
            ring
          · rw [Set.indicator_of_notMem hy']
            by_cases hyH : y' ∈ C87.halfSpaceOpen (2 * n - 1)
            · rw [Set.indicator_of_mem hyH]
              have hsum0 : (∑ c : FormIdx n p r, C83.W9.tildeCoeff sys v c.1 c.2 y' *
                    conj (G c y')) = 0 :=
                Finset.sum_eq_zero fun c _ => by simp [hv_tilde c y', hy']
              rw [hsum0, zero_mul]
            · rw [Set.indicator_of_notMem hyH]
        have hLHS := hv_eq_int (fun c y' => C83.W9.tildeCoeff sys (S.vartheta u) c.1 c.2 y')
        have hRHS := hv_eq_int (fun c y' => evalChartD2 S sys (chartData S sys p (r + 1))
          (fun a => C83.W9.tildeCoeff sys u a.1 a.2) c y')
        rw [S.dbarPred_succ] at hibp
        rw [← hLHS, ← hRHS, ← hR_pull, ← hibp, hgreen, hbdry0, add_zero]
      have h2 := congrArg conj h1
      simpa only [← integral_conj, map_mul, Complex.conj_conj, mul_comm] using h2
    have hEq := hEqOn hy
    have hk_ne : (sys.tildeKappa y : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sys.tildeKappa_pos (hU_sub hy)).ne'
    exact mul_right_cancel₀ hk_ne hEq

end ChartDifferentialCalculus

section IntrinsicBoundaryAndSubelliptic

/-- Defining-function-independent Neumann boundary condition `f_{IJ} = 0` (`S.normalIdx ∈ J`)
at any boundary point `z ∈ frontier S.Ω` (valid both inside and outside `S.Vr`). -/
def VanishesNormalIntrinsic {n p q : ℕ} (S : C83.W9.Setting n)
    (z : Cn n) (f : FormFiber n p q) : Prop :=
  ∀ (ρ : Cn n → ℝ) (Vρ : Set (Cn n)), z ∈ Vρ → IsDefiningOn S.Ω Vρ ρ →
    ∀ om : Fin n → Cn n, C83.W9.IsOrthonormalCoframeAt (S.G z) om →
      om S.normalIdx =
        ((C83.W9.covectorNormAt (S.G z) (C83.W9.delCovector (fun w => (ρ w : ℂ)) z))⁻¹ : ℂ) •
          C83.W9.delCovector (fun w => (ρ w : ℂ)) z →
      ∀ (I : MultiIdx n p) (J : MultiIdx n q),
        S.normalIdx ∈ J.1 → FormFiber.coeff (C83.W9.coframeCoeff om f) I J = 0

theorem vanishesNormalIntrinsic_iff_vanishesNormalAt {n p q : ℕ} {S : C83.W9.Setting n}
    {z : Cn n} (hzfr : z ∈ frontier S.Ω) (hzNhd : z ∈ S.Nhd) (hzVr : z ∈ S.Vr)
    (f : FormFiber n p q) :
    VanishesNormalIntrinsic S z f ↔ C83.W9.VanishesNormalAt S z f := by
  constructor
  · intro h om hom
    exact h S.r S.Vr hzVr S.isDefining_r om hom.1 hom.2
  · intro h ρ Vρ hzVρ hρ om hom hnorm I J hmemJ
    obtain ⟨c, hc_pos, hc_eq⟩ := exists_pos_fderiv_eq_smul_of_isDefiningOn S.isOpen_Ω hzfr
      S.isDefining_r hzVr hρ hzVρ
    have hdiffr : DifferentiableAt ℝ S.r z :=
      (S.isDefining_r.smooth.differentiableOn (by simp)).differentiableAt
        (S.isDefining_r.isOpen.mem_nhds hzVr)
    have hdiffρ : DifferentiableAt ℝ ρ z :=
      (hρ.smooth.differentiableOn (by simp)).differentiableAt (hρ.isOpen.mem_nhds hzVρ)
    have hdel_eq : C83.W9.delCovector (fun w => (ρ w : ℂ)) z = (c : ℂ) • C83.W9.delR S z := by
      apply Cn.ext
      intro k
      have hfcplx_r : ∀ u : Cn n, fderiv ℝ (cplx S.r) z u = (fderiv ℝ S.r z u : ℂ) := by
        intro u
        have hcomp := fderiv_comp z Complex.ofRealCLM.differentiableAt hdiffr
        rw [Complex.ofRealCLM.fderiv] at hcomp
        exact congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hcomp
      have hfcplx_ρ : ∀ u : Cn n,
          fderiv ℝ (fun w => (ρ w : ℂ)) z u = (fderiv ℝ ρ z u : ℂ) := by
        intro u
        have hcomp := fderiv_comp z Complex.ofRealCLM.differentiableAt hdiffρ
        rw [Complex.ofRealCLM.fderiv] at hcomp
        exact congrArg (fun T : Cn n →L[ℝ] ℂ => T u) hcomp
      change dz k (fun w => (ρ w : ℂ)) z = (c : ℂ) * dz k (cplx S.r) z
      simp only [dz, dzDir, hfcplx_ρ, hfcplx_r, hc_eq, smul_apply,
        smul_eq_mul, Complex.ofReal_mul]
      ring
    have hnorm_eq : C83.W9.covectorNormAt (S.G z) (C83.W9.delCovector (fun w => (ρ w : ℂ)) z) =
        c * C83.W9.delRNorm S z := by
      rw [hdel_eq]
      exact covectorNormAt_ofReal_smul (S.G z) hc_pos.le (C83.W9.delR S z)
    have hdel_pos : 0 < C83.W9.delRNorm S z := C83.W9.delRNorm_pos S hzVr hzNhd
    have hom_n : om S.normalIdx = ((C83.W9.delRNorm S z)⁻¹ : ℂ) • C83.W9.delR S z := by
      rw [hnorm, hnorm_eq, hdel_eq, smul_smul, ← Complex.ofReal_inv]
      congr 1
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hd0 : (C83.W9.delRNorm S z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdel_pos.ne'
      push_cast
      field_simp [hc0, hd0]
    exact h om ⟨hom, hom_n⟩ I J hmemJ

section SmoothDomQHelpers

private lemma sdq_smoothOnClosureW9_of_contDiff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (Cn n)} {f : Cn n → F} (hf : ContDiff ℝ ∞ f) :
    C83.W9.SmoothOnClosureW9 Ω f := by
  intro k
  refine ⟨(hf.of_le (by simp)).contDiffOn, hf.continuous.continuousOn, fun m _ _ => ?_⟩
  exact ⟨iteratedFDeriv ℝ m f, (hf.continuous_iteratedFDeriv (by simp)).continuousOn,
    fun _ _ => rfl⟩

private lemma sdq_dbarPartial_eq_dzbar {n : ℕ} (k : Fin n) (f : Cn n → ℂ) (z : Cn n) :
    CConvexGromov.dbarPartial k f z = dzbar k f z := by
  have he : (EuclideanSpace.single k (1 : ℂ) : Cn n) = Cn.e k := by
    apply Cn.ext
    intro i
    simp [Cn.e, PiLp.single_apply]
  have hie : (EuclideanSpace.single k Complex.I : Cn n) = Complex.I • Cn.e k := by
    apply Cn.ext
    intro i
    simp [Cn.e, PiLp.single_apply, PiLp.smul_apply, smul_eq_mul]
  unfold CConvexGromov.dbarPartial dzbar dzbarDir
  rw [he, hie]

private lemma sdq_classicalDbarCoeff_eq_dbarCoord {n p r : ℕ} (v : PQForm n p r)
    (I₀ : MultiIdx n p) (J : MultiIdx n (r + 1)) (z : Cn n) :
    koszulSign p * CConvexGromov.classicalDbarCoeff (fun I => PQForm.coeff v I₀ I) J z =
      PQForm.coeff (C87.dbarCoord v) I₀ J z := by
  unfold CConvexGromov.classicalDbarCoeff C87.dbarCoord
  simp only [PQForm.coeff, PQForm.ofCoeff]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [sdq_dbarPartial_eq_dzbar]

private def HasContFDerivOnClosure {n : ℕ} (S : C83.W9.Setting n) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : Cn n → F) : Prop :=
  ContDiffOn ℝ 1 f S.Ω ∧ ContinuousOn f (closure S.Ω) ∧
    ∃ Df : Cn n → (Cn n →L[ℝ] F),
      ContinuousOn Df (closure S.Ω) ∧ ∀ z ∈ S.Ω, Df z = fderiv ℝ f z

private lemma sdq_hasContFDeriv_of_smoothOnClosureW9 {n : ℕ} (S : C83.W9.Setting n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cn n → F}
    (hf : C83.W9.SmoothOnClosureW9 S.Ω f) : HasContFDerivOnClosure S f := by
  have h1 := hf 1
  obtain ⟨hcd, hcont, hder⟩ := h1
  obtain ⟨D1, hD1_cont, hD1_eq⟩ := hder 1 le_rfl le_rfl
  let e := continuousMultilinearCurryFin1 ℝ (Cn n) F
  refine ⟨by simpa using hcd, by simpa using hcont, fun z => e (D1 z),
    e.continuous.comp_continuousOn (by simpa using hD1_cont), fun z hz => ?_⟩
  have hDz := hD1_eq z ⟨Set.mem_univ z, hz⟩
  ext v
  simp [e, hDz, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]

private lemma sdq_hasContFDeriv_of_contDiffOn_nhd {n : ℕ} (S : C83.W9.Setting n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cn n → F}
    (hf : ContDiffOn ℝ ∞ f S.Nhd) : HasContFDerivOnClosure S f := by
  refine ⟨(hf.mono S.sub_Nhd).of_le (by simp), hf.continuousOn.mono S.closure_sub_Nhd,
    fderiv ℝ f, ?_, fun _ _ => rfl⟩
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ f) S.Nhd :=
    hf.fderiv_of_isOpen S.isOpen_Nhd le_rfl
  exact hfd.continuousOn.mono S.closure_sub_Nhd

private lemma sdq_hasContFDeriv_clm {n : ℕ} {S : C83.W9.Setting n}
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    (T : F₁ →L[ℝ] F₂) {f : Cn n → F₁} (hf : HasContFDerivOnClosure S f) :
    HasContFDerivOnClosure S (fun z => T (f z)) := by
  obtain ⟨hcd, hcont, Df, hDf_cont, hDf_eq⟩ := hf
  refine ⟨T.contDiff.comp_contDiffOn hcd, T.continuous.comp_continuousOn hcont,
    fun z => T.comp (Df z),
    (ContinuousLinearMap.compL ℝ (Cn n) F₁ F₂ T).continuous.comp_continuousOn hDf_cont,
    fun z hz => ?_⟩
  have hdiff : DifferentiableAt ℝ f z :=
    (hcd.differentiableOn one_ne_zero).differentiableAt (S.isOpen_Ω.mem_nhds hz)
  dsimp only
  rw [hDf_eq z hz]
  exact (T.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv.symm

private lemma sdq_hasContFDeriv_const {n : ℕ} (S : C83.W9.Setting n)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    HasContFDerivOnClosure S (fun _ => c) :=
  ⟨contDiffOn_const, continuousOn_const, fun _ => 0, continuousOn_const,
    fun _ _ => (fderiv_const_apply c).symm⟩

private lemma sdq_hasContFDeriv_add {n : ℕ} {S : C83.W9.Setting n}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : Cn n → F}
    (hf : HasContFDerivOnClosure S f) (hg : HasContFDerivOnClosure S g) :
    HasContFDerivOnClosure S (fun z => f z + g z) := by
  obtain ⟨hf_cd, hf_cont, Df, hDf_cont, hDf_eq⟩ := hf
  obtain ⟨hg_cd, hg_cont, Dg, hDg_cont, hDg_eq⟩ := hg
  refine ⟨hf_cd.add hg_cd, hf_cont.add hg_cont, fun z => Df z + Dg z, hDf_cont.add hDg_cont,
    fun z hz => ?_⟩
  have hdf : DifferentiableAt ℝ f z :=
    (hf_cd.differentiableOn one_ne_zero).differentiableAt (S.isOpen_Ω.mem_nhds hz)
  have hdg : DifferentiableAt ℝ g z :=
    (hg_cd.differentiableOn one_ne_zero).differentiableAt (S.isOpen_Ω.mem_nhds hz)
  dsimp only
  rw [hDf_eq z hz, hDg_eq z hz]
  exact (fderiv_add hdf hdg).symm

private lemma sdq_hasContFDeriv_mul {n : ℕ} {S : C83.W9.Setting n} {f g : Cn n → ℂ}
    (hf : HasContFDerivOnClosure S f) (hg : HasContFDerivOnClosure S g) :
    HasContFDerivOnClosure S (fun z => f z * g z) := by
  obtain ⟨hf_cd, hf_cont, Df, hDf_cont, hDf_eq⟩ := hf
  obtain ⟨hg_cd, hg_cont, Dg, hDg_cont, hDg_eq⟩ := hg
  refine ⟨hf_cd.mul hg_cd, hf_cont.mul hg_cont, fun z => f z • Dg z + g z • Df z,
    (hf_cont.smul hDg_cont).add (hg_cont.smul hDf_cont), fun z hz => ?_⟩
  have hdf : DifferentiableAt ℝ f z :=
    (hf_cd.differentiableOn one_ne_zero).differentiableAt (S.isOpen_Ω.mem_nhds hz)
  have hdg : DifferentiableAt ℝ g z :=
    (hg_cd.differentiableOn one_ne_zero).differentiableAt (S.isOpen_Ω.mem_nhds hz)
  dsimp only
  rw [hDf_eq z hz, hDg_eq z hz]
  exact (fderiv_mul hdf hdg).symm

private lemma sdq_hasContFDeriv_sum {n : ℕ} {S : C83.W9.Setting n} {ι : Type*}
    {s : Finset ι} {f : ι → Cn n → ℂ} (hf : ∀ i ∈ s, HasContFDerivOnClosure S (f i)) :
    HasContFDerivOnClosure S (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using sdq_hasContFDeriv_const S (0 : ℂ)
  | @insert a s ha ih =>
    have hsum : (fun z => ∑ i ∈ insert a s, f i z) = fun z => f a z + ∑ i ∈ s, f i z := by
      funext z
      exact Finset.sum_insert ha
    rw [hsum]
    exact sdq_hasContFDeriv_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sdq_hasContFDeriv_prod {n : ℕ} {S : C83.W9.Setting n} {ι : Type*}
    {s : Finset ι} {f : ι → Cn n → ℂ} (hf : ∀ i ∈ s, HasContFDerivOnClosure S (f i)) :
    HasContFDerivOnClosure S (fun z => ∏ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using sdq_hasContFDeriv_const S (1 : ℂ)
  | @insert a s ha ih =>
    have hprod : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      funext z
      exact Finset.prod_insert ha
    rw [hprod]
    exact sdq_hasContFDeriv_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sdq_fderivLim_continuousOn {n : ℕ} {S : C83.W9.Setting n}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Cn n → F}
    (hf : HasContFDerivOnClosure S f) :
    ContinuousOn (C83.W9.fderivLim S.Ω f) (closure S.Ω) := by
  obtain ⟨_, _, Df, hDf_cont, hDf_eq⟩ := hf
  refine hDf_cont.congr fun z hz => ?_
  have hten : Filter.Tendsto (fderiv ℝ f) (𝓝[S.Ω] z) (𝓝 (Df z)) := by
    have h1 : Filter.Tendsto Df (𝓝[S.Ω] z) (𝓝 (Df z)) :=
      (hDf_cont z hz).mono_left (nhdsWithin_mono z subset_closure)
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact hDf_eq w hw
  exact C83.W9.fderivLim_eq_of_tendsto hz hten

private lemma sdq_dzLim_continuousOn {n : ℕ} {S : C83.W9.Setting n} (j : Fin n)
    {f : Cn n → ℂ} (hf : HasContFDerivOnClosure S f) :
    ContinuousOn (C83.W9.dzLim S.Ω j f) (closure S.Ω) := by
  have hfd := sdq_fderivLim_continuousOn hf
  have h1 : ContinuousOn (fun z => C83.W9.fderivLim S.Ω f z (Cn.e j)) (closure S.Ω) :=
    (ContinuousLinearMap.apply ℝ ℂ (Cn.e j)).continuous.comp_continuousOn hfd
  have h2 : ContinuousOn (fun z => C83.W9.fderivLim S.Ω f z (Complex.I • Cn.e j)) (closure S.Ω) :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e j)).continuous.comp_continuousOn hfd
  exact continuousOn_const.mul (h1.sub (continuousOn_const.mul h2))

private lemma sdq_dzbarLim_continuousOn {n : ℕ} {S : C83.W9.Setting n} (j : Fin n)
    {f : Cn n → ℂ} (hf : HasContFDerivOnClosure S f) :
    ContinuousOn (C83.W9.dzbarLim S.Ω j f) (closure S.Ω) := by
  have hfd := sdq_fderivLim_continuousOn hf
  have h1 : ContinuousOn (fun z => C83.W9.fderivLim S.Ω f z (Cn.e j)) (closure S.Ω) :=
    (ContinuousLinearMap.apply ℝ ℂ (Cn.e j)).continuous.comp_continuousOn hfd
  have h2 : ContinuousOn (fun z => C83.W9.fderivLim S.Ω f z (Complex.I • Cn.e j)) (closure S.Ω) :=
    (ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e j)).continuous.comp_continuousOn hfd
  exact continuousOn_const.mul (h1.add (continuousOn_const.mul h2))

private lemma sdq_continuousOn_formFiber_of_coeff {n p s : ℕ} {K : Set (Cn n)}
    (f : PQForm n p s) (hf : ∀ I J, ContinuousOn (PQForm.coeff f I J) K) :
    ContinuousOn f K := by
  have heq : f = fun z => ∑ a : FormIdx n p s,
      PQForm.coeff f a.1 a.2 z • (PiLp.single 2 a (1 : ℂ) : FormFiber n p s) := by
    funext z
    apply FormFiber.ext
    intro I J
    let pIJ := (EuclideanSpace.proj (I, J) : FormFiber n p s →L[ℂ] ℂ)
    change pIJ (f z) = pIJ (∑ a : FormIdx n p s,
      PQForm.coeff f a.1 a.2 z • (PiLp.single 2 a (1 : ℂ) : FormFiber n p s))
    rw [map_sum]
    have hterm : ∀ a : FormIdx n p s,
        pIJ (PQForm.coeff f a.1 a.2 z • (PiLp.single 2 a (1 : ℂ) : FormFiber n p s)) =
          if a = (I, J) then pIJ (f z) else 0 := by
      intro a
      rw [map_smul, smul_eq_mul]
      change PQForm.coeff f a.1 a.2 z * (PiLp.single 2 a (1 : ℂ) : FormFiber n p s).ofLp (I, J) = _
      rw [PiLp.single_apply]
      by_cases ha : a = (I, J)
      · subst ha
        simp only [↓reduceIte, mul_one]
        rfl
      · have hne : (I, J) ≠ a := fun h => ha h.symm
        simp only [ha, hne, ↓reduceIte, mul_zero]
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [heq]
  exact continuousOn_finsetSum Finset.univ fun a _ =>
    (hf a.1 a.2).smul continuousOn_const

private lemma sdq_dbar_continuousOn {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u) :
    ContinuousOn (S.dbar u) (closure S.Ω) := by
  have hu_fd := sdq_hasContFDeriv_of_smoothOnClosureW9 S hu_sm
  refine sdq_continuousOn_formFiber_of_coeff (S.dbar u) fun I J => ?_
  have hc_fd : ∀ K : MultiIdx n q, HasContFDerivOnClosure S (PQForm.coeff u I K) := fun K =>
    sdq_hasContFDeriv_clm ((EuclideanSpace.proj (I, K) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ)
      hu_fd
  have heq : PQForm.coeff (S.dbar u) I J = fun z =>
      koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * C83.W9.dzbarLim S.Ω k.1 (PQForm.coeff u I (J.erase k.1 k.2)) z := by
    funext z
    simp [C83.W9.Setting.dbar, PQForm.coeff, PQForm.ofCoeff]
  rw [heq]
  exact continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
    continuousOn_const.mul (sdq_dzbarLim_continuousOn k.1 (hc_fd _)))

private lemma sdq_vartheta_continuousOn {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u) :
    ContinuousOn (S.vartheta u) (closure S.Ω) := by
  have hu_fd := sdq_hasContFDeriv_of_smoothOnClosureW9 S hu_sm
  have hκ_fd : HasContFDerivOnClosure S (fun z => (S.kappa z : ℂ)) :=
    sdq_hasContFDeriv_of_contDiffOn_nhd S
      (Complex.ofRealCLM.contDiff.comp_contDiffOn S.contDiffOn_kappa)
  have hG_fd : ∀ r c : Fin n, HasContFDerivOnClosure S (fun z => S.G z r c) := fun r c =>
    sdq_hasContFDeriv_of_contDiffOn_nhd S (S.smooth_G r c)
  have hinvG_fd : ∀ r c : Fin n, HasContFDerivOnClosure S (fun z => (S.G z)⁻¹ r c) := fun r c =>
    sdq_hasContFDeriv_of_contDiffOn_nhd S (S.contDiffOn_inv_G r c)
  let tH : PQForm n p q := fun z => (S.kappa z : ℂ) • C83.W9.metricSharp (S.G z) (u z)
  have htH_fd : ∀ I J, HasContFDerivOnClosure S (PQForm.coeff tH I J) := by
    intro I J
    have heq : PQForm.coeff tH I J = fun z =>
        (S.kappa z : ℂ) * ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
          PQForm.coeff u I' J' z *
            (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
            (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det := by
      funext z
      simp [tH, PQForm.coeff, FormFiber.coeff, C83.W9.metricSharp, C87.exteriorMap, Finset.mul_sum]
    rw [heq]
    refine sdq_hasContFDeriv_mul hκ_fd (sdq_hasContFDeriv_sum fun I' _ =>
      sdq_hasContFDeriv_sum fun J' _ => ?_)
    have hu_c : HasContFDerivOnClosure S (PQForm.coeff u I' J') :=
      sdq_hasContFDeriv_clm
        ((EuclideanSpace.proj (I', J') : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ) hu_fd
    have hd1 : HasContFDerivOnClosure S
        (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) := by
      have hdet : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin p, (S.G z)⁻¹ (I.toTuple k) (I'.toTuple (σ k)) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet]
      exact sdq_hasContFDeriv_sum fun σ _ =>
        sdq_hasContFDeriv_mul (sdq_hasContFDeriv_const S _)
          (sdq_hasContFDeriv_prod fun k _ => hinvG_fd _ _)
    have hd2 : HasContFDerivOnClosure S
        (fun z => (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) := by
      have hdet : (fun z => (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin q, (S.G z)⁻¹ (J'.toTuple (σ k)) (J.toTuple k) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet]
      exact sdq_hasContFDeriv_sum fun σ _ =>
        sdq_hasContFDeriv_mul (sdq_hasContFDeriv_const S _)
          (sdq_hasContFDeriv_prod fun k _ => hinvG_fd _ _)
    exact sdq_hasContFDeriv_mul (sdq_hasContFDeriv_mul hu_c hd1) hd2
  have hpre_fd : ∀ I k K, HasContFDerivOnClosure S (PQForm.prependBar tH I k K) := by
    intro I k K
    cases q with
    | zero =>
      have h0 : PQForm.prependBar tH I k K = fun _ => 0 :=
        funext fun z => by simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_zero]
      rw [h0]
      exact sdq_hasContFDeriv_const S 0
    | succ r =>
      by_cases hk : k ∈ K.1
      · have h0 : PQForm.prependBar tH I k K = fun _ => 0 := by
          funext z
          dsimp only [PQForm.prependBar, FormFiber.prependBar]
          rw [prependCoeff_succ, formCoeffExt_of_mem _ hk]
        rw [h0]
        exact sdq_hasContFDeriv_const S 0
      · have heq : PQForm.prependBar tH I k K =
            fun z => wedgeSign K.1 k * PQForm.coeff tH I (MultiIdx.insert k K hk) z := by
          funext z
          dsimp only [PQForm.prependBar, FormFiber.prependBar]
          rw [prependCoeff_succ, formCoeffExt_of_notMem _ hk]
          rfl
        rw [heq]
        exact sdq_hasContFDeriv_mul (sdq_hasContFDeriv_const S _) (htH_fd I _)
  have hκ_inv_cont : ContinuousOn (fun z => ((S.kappa z)⁻¹ : ℂ)) (closure S.Ω) :=
    ContinuousOn.inv₀
      (Complex.ofRealCLM.continuous.comp_continuousOn S.continuousOn_kappa_closure)
      fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (S.closure_sub_Nhd hz)).ne'
  refine sdq_continuousOn_formFiber_of_coeff (S.vartheta u) fun I K => ?_
  have heq : PQForm.coeff (S.vartheta u) I K = fun z =>
      ((S.kappa z)⁻¹ : ℂ) * ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (q - 1),
        (-koszulSign p * ∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar tH I' k K') z) *
          ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
          ((S.G z).submatrix K'.toTuple K.toTuple).det := by
    funext z
    unfold C83.W9.Setting.vartheta
    simp [tH, PQForm.coeff, FormFiber.coeff, C83.W9.metricFlat, C87.exteriorMap, Finset.mul_sum]
  rw [heq]
  refine hκ_inv_cont.mul (continuousOn_finsetSum _ fun I' _ =>
    continuousOn_finsetSum _ fun K' _ => ?_)
  have hdz : ContinuousOn
      (fun z => -koszulSign p * ∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar tH I' k K') z)
      (closure S.Ω) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
      sdq_dzLim_continuousOn k (hpre_fd I' k K'))
  have hd1 : ContinuousOn
      (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) (closure S.Ω) := by
    have hdet : (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin p, S.G z (I.toTuple k) (I'.toTuple (σ k)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet]
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun k _ => (hG_fd _ _).2.1)
  have hd2 : ContinuousOn
      (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) (closure S.Ω) := by
    have hdet : (fun z => ((S.G z).submatrix K'.toTuple K.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin (q - 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ k : Fin (q - 1), S.G z (K'.toTuple (σ k)) (K.toTuple k) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [hdet]
    exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
      (continuousOn_finsetProd _ fun k _ => (hG_fd _ _).2.1)
  exact (hdz.mul hd1).mul hd2

private lemma sdq_memL2Form_of_continuousOn_closure {n p q : ℕ} (S : C83.W9.Setting n)
    (f : PQForm n p q) (hf : ContinuousOn f (closure S.Ω)) :
    C83.W9.MemL2Form S f := by
  rw [W9KohnNirenberg.memL2Form_iff_memEuclidL2Form]
  refine ⟨(hf.mono subset_closure).aestronglyMeasurable S.isOpen_Ω.measurableSet, ?_⟩
  exact ((hf.norm.pow 2).integrableOn_compact S.isCompact_closure).mono_set subset_closure

private lemma sdq_isWeakDbar_of_smoothOnClosureW9 {n p q : ℕ} (S : C83.W9.Setting n)
    {u : PQForm n p q} (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u) :
    C83.W9.IsWeakDbar S u (S.dbar u) := by
  refine ⟨sdq_memL2Form_of_continuousOn_closure S u (C83.W9.SmoothOnClosureW9.continuousOn hu_sm),
    sdq_memL2Form_of_continuousOn_closure S (S.dbar u) (sdq_dbar_continuousOn S hu_sm),
    fun I J ψ hψ => ?_⟩
  have hu_cd : ContDiffOn ℝ ∞ u S.Ω := by simpa using hu_sm.contDiffOn_inter
  have heq_set : (∫ z in S.Ω, PQForm.coeff (S.dbar u) I J z * ψ z) =
      ∫ z in S.Ω, (koszulSign p * ∑ k ∈ J.1.attach,
        wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff u I (J.erase k.1 k.2)) z) * ψ z := by
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    change (S.dbar u z).ofLp (I, J) * ψ z = _
    rw [S.dbar_eq_dbarCoord_of_mem_open u hz]
    rfl
  rw [heq_set]
  have hterm : ∀ k ∈ J.1.attach,
      (∫ z in S.Ω, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u I (J.erase k.1 k.2)) z * ψ z) =
      -(wedgeSign J.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff u I (J.erase k.1 k.2) z * dzbar k.1 ψ z) := by
    intro k _
    let f : Cn n → ℂ := PQForm.coeff u I (J.erase k.1 k.2)
    have hf_cd : ContDiffOn ℝ ∞ f S.Ω :=
      ((EuclideanSpace.proj (I, J.erase k.1 k.2) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hu_cd
    let hfun : Cn n → ℂ := fun z => f z * ψ z
    have hfun_cd1 : ContDiff ℝ 1 hfun := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ S.Ω
      · exact ((hf_cd.contDiffAt (S.isOpen_Ω.mem_nhds hz)).of_le (by simp)).mul
          ((hψ.1.contDiffAt).of_le (by simp))
      · have hnot : z ∉ tsupport ψ := fun hm => hz (hψ.2.2 hm)
        have hloc : hfun =ᶠ[𝓝 z] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw => by simp [hfun, hw]
        exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq hloc
    have hfun_cs : HasCompactSupport hfun := hψ.2.1.mul_left
    have h0e := CConvexGromov.integral_fderiv_eq_zero hfun_cd1 hfun_cs (Cn.e k.1)
    have h0i := CConvexGromov.integral_fderiv_eq_zero hfun_cd1 hfun_cs (Complex.I • Cn.e k.1)
    have hdz_int : (∫ z : Cn n, dzbar k.1 hfun z) = 0 := by
      have heq : (fun z : Cn n => dzbar k.1 hfun z) =
          fun z => (1 / 2 : ℂ) * (fderiv ℝ hfun z (Cn.e k.1) +
            Complex.I * fderiv ℝ hfun z (Complex.I • Cn.e k.1)) := rfl
      rw [heq, integral_const_mul, integral_add]
      · rw [integral_const_mul, h0e, h0i, mul_zero, add_zero, mul_zero]
      · exact ((hfun_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
          (hfun_cs.fderiv_apply ℝ _)
      · have hcs1 : HasCompactSupport (fun z => fderiv ℝ hfun z (Complex.I • Cn.e k.1)) :=
          hfun_cs.fderiv_apply ℝ _
        exact (continuous_const.mul
          ((hfun_cd1.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hcs1.isCompact fun z hz =>
            subset_closure fun h0 => hz (by simp [h0]))
    have h_om : Set.EqOn (fun z => dzbar k.1 hfun z)
        (fun z => dzbar k.1 f z * ψ z + f z * dzbar k.1 ψ z) S.Ω := by
      intro z hz
      have hdf : DifferentiableAt ℝ f z :=
        (hf_cd.differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hz)
      have hdψ : DifferentiableAt ℝ ψ z := hψ.1.differentiable (by simp) z
      have hfd := fderiv_mul hdf hdψ
      change fderiv ℝ hfun z = f z • fderiv ℝ ψ z + ψ z • fderiv ℝ f z at hfd
      have he1 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Cn.e k.1)) hfd
      have he2 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Complex.I • Cn.e k.1)) hfd
      simp only [dzbar, dzbarDir, add_apply, smul_apply, smul_eq_mul] at he1 he2 ⊢
      rw [he1, he2]
      ring
    have h_compl : ∀ z ∉ S.Ω, dzbar k.1 hfun z = 0 := by
      intro z hz
      have hnot : z ∉ tsupport ψ := fun hm => hz (hψ.2.2 hm)
      have hloc : hfun =ᶠ[𝓝 z] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hnot).mono fun w hw => by simp [hfun, hw]
      have hfd0 : fderiv ℝ hfun z = 0 := by
        rw [hloc.fderiv_eq]; exact fderiv_const_apply 0
      simp [dzbar, dzbarDir, hfd0]
    have hset_hfun : ∫ z in S.Ω, dzbar k.1 hfun z = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero h_compl]
      exact hdz_int
    have hiA : IntegrableOn (fun z => dzbar k.1 f z * ψ z) S.Ω volume := by
      have hf_fd := sdq_hasContFDeriv_of_smoothOnClosureW9 S hu_sm
      have hcf_fd : HasContFDerivOnClosure S f :=
        sdq_hasContFDeriv_clm
          ((EuclideanSpace.proj (I, J.erase k.1 k.2) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ)
          hf_fd
      obtain ⟨_, _, Df, hDf_cont, hDf_eq⟩ := hcf_fd
      have hdzf_cont : ContinuousOn (fun z => dzbar k.1 f z) S.Ω := by
        have hcont_cl : ContinuousOn (fun z => (1 / 2 : ℂ) *
            (Df z (Cn.e k.1) + Complex.I * Df z (Complex.I • Cn.e k.1))) (closure S.Ω) :=
          continuousOn_const.mul
            (((ContinuousLinearMap.apply ℝ ℂ (Cn.e k.1)).continuous.comp_continuousOn hDf_cont).add
              (continuousOn_const.mul
                ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e k.1)).continuous.comp_continuousOn
                  hDf_cont)))
        refine (hcont_cl.mono subset_closure).congr fun z hz => ?_
        simp [dzbar, dzbarDir, hDf_eq z hz]
      have hK_cont : ContinuousOn (fun z => dzbar k.1 f z * ψ z) (tsupport ψ) :=
        (hdzf_cont.mono hψ.2.2).mul hψ.1.continuous.continuousOn
      have hK_int : IntegrableOn (fun z => dzbar k.1 f z * ψ z) (tsupport ψ) volume :=
        hK_cont.integrableOn_compact hψ.2.1.isCompact
      rw [← MeasureTheory.integrable_indicator_iff hψ.2.1.isCompact.measurableSet] at hK_int
      rw [← MeasureTheory.integrable_indicator_iff S.isOpen_Ω.measurableSet]
      have h_ind_eq : (tsupport ψ).indicator (fun z => dzbar k.1 f z * ψ z) =
          S.Ω.indicator (fun z => dzbar k.1 f z * ψ z) := by
        funext z
        by_cases hz_ts : z ∈ tsupport ψ
        · simp [hz_ts, hψ.2.2 hz_ts]
        · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz_ts
          by_cases hz_Ω : z ∈ S.Ω <;> simp [hz_ts, hz_Ω, hψ0]
      rwa [← h_ind_eq]
    have hiB : IntegrableOn (fun z => f z * dzbar k.1 ψ z) S.Ω volume := by
      have hf_cont : ContinuousOn f (closure S.Ω) :=
        ((EuclideanSpace.proj (I, J.erase k.1 k.2) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).continuous.comp_continuousOn
          (C83.W9.SmoothOnClosureW9.continuousOn hu_sm)
      have hdzψ_cd : Continuous (fun z => dzbar k.1 ψ z) :=
        continuous_const.mul
          (((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const).add
            (continuous_const.mul ((hψ.1.continuous_fderiv (by simp)).clm_apply continuous_const)))
      have hK_cont : ContinuousOn (fun z => f z * dzbar k.1 ψ z) (closure S.Ω) :=
        hf_cont.mul hdzψ_cd.continuousOn
      exact (hK_cont.integrableOn_compact S.isCompact_closure).mono_set subset_closure
    have hsum0 : (∫ z in S.Ω, dzbar k.1 f z * ψ z) + ∫ z in S.Ω, f z * dzbar k.1 ψ z = 0 := by
      rw [← integral_add hiA hiB]
      rw [← hset_hfun]
      exact setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => (h_om hz).symm
    have hmul : ∫ z in S.Ω, dzbar k.1 f z * ψ z = -∫ z in S.Ω, f z * dzbar k.1 ψ z :=
      eq_neg_of_add_eq_zero_left hsum0
    rw [show (fun z => wedgeSign J.1 k.1 * dzbar k.1 f z * ψ z) =
        fun z => wedgeSign J.1 k.1 * (dzbar k.1 f z * ψ z) from funext fun z => by ring,
      integral_const_mul, hmul, mul_neg]
  have hint_sum : ∀ k ∈ J.1.attach,
      IntegrableOn (fun z => wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u I (J.erase k.1 k.2)) z * ψ z) S.Ω volume := by
    intro k _
    let f : Cn n → ℂ := PQForm.coeff u I (J.erase k.1 k.2)
    have hf_fd := sdq_hasContFDeriv_of_smoothOnClosureW9 S hu_sm
    have hcf_fd : HasContFDerivOnClosure S f :=
      sdq_hasContFDeriv_clm
        ((EuclideanSpace.proj (I, J.erase k.1 k.2) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ)
        hf_fd
    obtain ⟨_, _, Df, hDf_cont, hDf_eq⟩ := hcf_fd
    have hdzf_cont : ContinuousOn (fun z => dzbar k.1 f z) S.Ω := by
      have hcont_cl : ContinuousOn (fun z => (1 / 2 : ℂ) *
          (Df z (Cn.e k.1) + Complex.I * Df z (Complex.I • Cn.e k.1))) (closure S.Ω) :=
        continuousOn_const.mul
          (((ContinuousLinearMap.apply ℝ ℂ (Cn.e k.1)).continuous.comp_continuousOn hDf_cont).add
            (continuousOn_const.mul
              ((ContinuousLinearMap.apply ℝ ℂ (Complex.I • Cn.e k.1)).continuous.comp_continuousOn
                hDf_cont)))
      refine (hcont_cl.mono subset_closure).congr fun z hz => ?_
      simp [dzbar, dzbarDir, hDf_eq z hz]
    have hK_cont : ContinuousOn (fun z => wedgeSign J.1 k.1 * dzbar k.1 f z * ψ z) (tsupport ψ) :=
      ((continuousOn_const.mul (hdzf_cont.mono hψ.2.2)).mul hψ.1.continuous.continuousOn)
    have hK_int : MeasureTheory.IntegrableOn
        (fun z => wedgeSign J.1 k.1 * dzbar k.1 f z * ψ z) (tsupport ψ) volume :=
      hK_cont.integrableOn_compact hψ.2.1.isCompact
    rw [← MeasureTheory.integrable_indicator_iff hψ.2.1.isCompact.measurableSet] at hK_int
    rw [← MeasureTheory.integrable_indicator_iff S.isOpen_Ω.measurableSet]
    have h_ind_eq : (tsupport ψ).indicator (fun z => wedgeSign J.1 k.1 * dzbar k.1 f z * ψ z) =
        S.Ω.indicator (fun z => wedgeSign J.1 k.1 * dzbar k.1 f z * ψ z) := by
      funext z
      by_cases hz_ts : z ∈ tsupport ψ
      · simp [hz_ts, hψ.2.2 hz_ts]
      · have hψ0 : ψ z = 0 := image_eq_zero_of_notMem_tsupport hz_ts
        by_cases hz_Ω : z ∈ S.Ω <;> simp [hz_ts, hz_Ω, hψ0]
    rwa [← h_ind_eq]
  have hexp : (fun z => koszulSign p *
      (∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u I (J.erase k.1 k.2)) z) * ψ z) =
      fun z => koszulSign p * ∑ k ∈ J.1.attach,
        (wedgeSign J.1 k.1 *
          dzbar k.1 (PQForm.coeff u I (J.erase k.1 k.2)) z * ψ z) := by
    funext z
    rw [mul_assoc, Finset.sum_mul]
  rw [hexp, integral_const_mul, integral_finsetSum J.1.attach hint_sum]
  have hsum : (∑ k ∈ J.1.attach, ∫ z in S.Ω,
      wedgeSign J.1 k.1 *
        dzbar k.1 (PQForm.coeff u I (J.erase k.1 k.2)) z * ψ z) =
      -(∑ k ∈ J.1.attach, wedgeSign J.1 k.1 *
        ∫ z in S.Ω, PQForm.coeff u I (J.erase k.1 k.2) z * dzbar k.1 ψ z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k hk => hterm k hk
  rw [hsum, mul_neg]

private def sdq_localSetting {n : ℕ} (S : C83.W9.Setting n) (p : Cn n)
    (hp : p ∈ frontier S.Ω) (Vρ : Set (Cn n)) (hpV : p ∈ Vρ) (ρ : Cn n → ℝ)
    (hρ : IsDefiningOn S.Ω Vρ ρ) : C83.W9.Setting n :=
  { S with
    z₀ := p
    hz₀ := hp
    Vr := Vρ
    z₀_mem_Vr := hpV
    r := ρ
    isDefining_r := hρ }

private lemma sdq_exists_admissibleSystem_at_frontier {n : ℕ} (S : C83.W9.Setting n)
    {p : Cn n} (hp : p ∈ frontier S.Ω) :
    ∃ (Vρ : Set (Cn n)) (hpV : p ∈ Vρ) (ρ : Cn n → ℝ) (hρ : IsDefiningOn S.Ω Vρ ρ)
      (_sys : C83.W9.AdmissibleSystem (sdq_localSetting S p hp Vρ hpV ρ hρ)), True := by
  obtain ⟨ρ, U, hU_nhds, hρ_cd, hρ_mem, hρ_drp⟩ := S.hasSmoothBoundary_Ω p hp
  have hp_Nhd : p ∈ S.Nhd := S.frontier_sub_Nhd hp
  have hUN_nhds : U ∩ S.Nhd ∈ 𝓝 p :=
    Filter.inter_mem hU_nhds (S.isOpen_Nhd.mem_nhds hp_Nhd)
  obtain ⟨U₁, hU₁_sub, hU₁_open, hp_U₁⟩ := mem_nhds_iff.mp hUN_nhds
  have hρ_cd1 : ContDiffOn ℝ ∞ ρ U₁ := hρ_cd.mono (hU₁_sub.trans Set.inter_subset_left)
  have hfd_cont : ContinuousOn (fderiv ℝ ρ) U₁ :=
    hρ_cd1.continuousOn_fderiv_of_isOpen hU₁_open (by simp)
  have hfd_nhds : {z | fderiv ℝ ρ z ≠ 0} ∈ 𝓝 p :=
    (hfd_cont.continuousAt (hU₁_open.mem_nhds hp_U₁)).preimage_mem_nhds
      (isOpen_compl_singleton.mem_nhds hρ_drp)
  obtain ⟨Vρ, hVρ_sub, hVρ_open, hp_Vρ⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hU₁_open.mem_nhds hp_U₁) hfd_nhds)
  have hVρ_U₁ : Vρ ⊆ U₁ := hVρ_sub.trans Set.inter_subset_left
  have hVρ_U : Vρ ⊆ U := hVρ_U₁.trans (hU₁_sub.trans Set.inter_subset_left)
  have hVρ_Nhd : Vρ ⊆ S.Nhd := hVρ_U₁.trans (hU₁_sub.trans Set.inter_subset_right)
  have hρ_def : IsDefiningOn S.Ω Vρ ρ :=
    { isOpen := hVρ_open
      smooth := hρ_cd.mono hVρ_U
      dr_ne := fun z hz => (hVρ_sub hz).2
      mem_iff := fun z hz => hρ_mem z (hVρ_U hz) }
  let S_p := sdq_localSetting S p hp Vρ hp_Vρ ρ hρ_def
  obtain ⟨R₁, L, hR₁_pos, hball₁, hL_cd, hL_orth, hL_tan, hL_im, hL_pos, _⟩ :=
    Catlin.Standard.Algebra.exists_strongly_adapted_frame_ball S.hn hVρ_open hp_Vρ
      hρ_def.smooth (hρ_def.dr_ne p hp_Vρ) (fun a b => (S.smooth_G a b).mono hVρ_Nhd)
      (fun z hz => S.posDef_G z (hVρ_Nhd hz))
  let f : Fin 1 → Cn n → ℝ := fun _ z => ρ z
  have hf_cd : ∀ i : Fin 1, ContDiffOn ℝ ∞ (f i) (Metric.ball p R₁) := fun _ =>
    hρ_def.smooth.mono hball₁
  have hf_lin : ∀ z ∈ Metric.ball p R₁, LinearIndependent ℝ (fun i : Fin 1 => fderiv ℝ (f i) z) := by
    intro z hz
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.eq_zero i]
    have hcz : c 0 • fderiv ℝ ρ z = 0 := by simpa [f] using hc
    rcases smul_eq_zero.mp hcz with hc0 | hdr0
    · exact hc0
    · exact absurd hdr0 (hρ_def.dr_ne z (hball₁ hz))
  have hp_ball : p ∈ Metric.ball p R₁ := Metric.mem_ball_self hR₁_pos
  have hf_p : ∀ i : Fin 1, f i p = 0 := fun _ =>
    (S_p.mem_frontier_iff_of_mem_Vr hp_Vρ).mp hp
  have hfinrank : Module.finrank ℝ (Cn n) - 1 = 2 * n - 1 := by
    rw [(W9KohnNirenberg.cnRealEquiv n).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  obtain ⟨W, W', Φ, Ψ_sl, _, _, _, hW_open, hp_W, hW_ball, hW'_open, _,
      hΦ_cd, hΨ_cd, hMapsΦ, hMapsΨ, hLeft, hRight, _, _, hΦ2, _, _⟩ :=
    Catlin.Standard.Calculus.regularLevelSet_sliceChart_full Metric.isOpen_ball hf_cd hf_lin
      hp_ball hf_p hfinrank
  let toChart : C87.TangentialSpace (2 * n - 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ] C87.ChartSpace n :=
    (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) (EuclideanSpace ℝ (Fin 1))).prod
      ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.snd ℝ (C87.TangentialSpace (2 * n - 1)) (EuclideanSpace ℝ (Fin 1))))
  let fromChart : C87.ChartSpace n →L[ℝ] C87.TangentialSpace (2 * n - 1) × EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ).prod
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
          (WithLp.toLp 2 (fun _ : Fin 1 => (1 : ℝ)))).comp
        (ContinuousLinearMap.snd ℝ (C87.TangentialSpace (2 * n - 1)) ℝ))
  have hto_from : ∀ y : C87.ChartSpace n, toChart (fromChart y) = y := fun y =>
    Prod.ext rfl (by simp [toChart, fromChart, smul_eq_mul])
  have hfrom_to : ∀ y : C87.TangentialSpace (2 * n - 1) × EuclideanSpace ℝ (Fin 1),
      fromChart (toChart y) = y := fun y =>
    Prod.ext rfl (PiLp.ext fun i => by
      rw [Fin.eq_zero i]
      simp [toChart, fromChart, PiLp.smul_apply, smul_eq_mul])
  let Ψ : Cn n → C87.ChartSpace n := fun z => toChart (Φ z)
  let Ψinv : C87.ChartSpace n → Cn n := fun y => Ψ_sl (fromChart y)
  have him_eq : Ψ '' W = fromChart ⁻¹' W' := by
    ext y
    constructor
    · rintro ⟨z, hzW, rfl⟩
      change fromChart (toChart (Φ z)) ∈ W'
      rw [hfrom_to]
      exact hMapsΦ hzW
    · intro hy
      refine ⟨Ψinv y, hMapsΨ hy, ?_⟩
      change toChart (Φ (Ψ_sl (fromChart y))) = y
      rw [hRight _ hy, hto_from]
  let om : Fin n → Cn n → Cn n := fun a z => C83.W9.dualCoframeAt (fun j => L j z) a
  have hW_Vρ : W ⊆ Vρ := hW_ball.trans hball₁
  have hW_Nhd : W ⊆ S_p.Nhd := hW_Vρ.trans hVρ_Nhd
  have hL_ortho_W : ∀ z ∈ W, C87.IsOrthonormalAt (S.G z) (fun j => L j z) :=
    fun z hz => hL_orth z (hW_ball hz)
  refine ⟨Vρ, hp_Vρ, ρ, hρ_def, ?_, trivial⟩
  refine
    { Uc := W
      Ψ := Ψ
      Ψinv := Ψinv
      coframe := om
      isOpen_Uc := hW_open
      z₀_mem_Uc := hp_W
      Uc_sub_Vr := hW_Vρ
      Uc_sub_Nhd := hW_Nhd
      isOpen_image := by
        rw [him_eq]
        exact hW'_open.preimage fromChart.continuous
      smooth_Ψ := toChart.contDiff.comp_contDiffOn hΦ_cd
      smooth_Ψinv := by
        rw [him_eq]
        exact hΨ_cd.comp fromChart.contDiff.contDiffOn fun _ hy => hy
      left_inv := fun z hz => by
        change Ψ_sl (fromChart (toChart (Φ z))) = z
        rw [hfrom_to]
        exact hLeft z hz
      last_eq_r := fun z _ => by
        have h : (Ψ z).2 = (Φ z).2.ofLp 0 := rfl
        rw [h]
        exact hΦ2 z 0
      smooth_coframe := fun a => ?_
      orthonormal_coframe := fun z hz =>
        C83.W9.isOrthonormalCoframeAt_dualCoframeAt (hL_ortho_W z hz)
      normal_coframe := fun z hz => ?_ }
  · let A : Cn n → Matrix (Fin n) (Fin n) ℂ := fun z => C87.frameMatrix (fun j => L j z)
    have hA : ∀ i j : Fin n, ContDiffOn ℝ ∞ (fun z => A z i j) W := by
      intro i j
      have hLj : ContDiffOn ℝ ∞ (L j) W := (hL_cd j).mono hW_ball
      exact ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hLj
    have hdet : ContDiffOn ℝ ∞ (fun z => (A z).det) W := by
      have hdet' : (fun z => (A z).det) = fun z => ∑ σ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ c : Fin n, A z (σ c) c := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet']
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => hA (σ c) c)
    have hentry : ∀ i : Fin n, ContDiffOn ℝ ∞ (fun z => (A z)⁻¹ a i) W := by
      intro i
      have hadj : ContDiffOn ℝ ∞ (fun z => (A z).adjugate a i) W := by
        have heq : (fun z => (A z).adjugate a i) =
            fun z => (Matrix.updateRow (A z) i (Pi.single a 1)).det := by
          funext z; rw [Matrix.adjugate_apply]
        rw [heq]
        have hdet' : (fun z => (Matrix.updateRow (A z) i (Pi.single a 1)).det) =
            fun z => ∑ σ : Equiv.Perm (Fin n),
              ((Equiv.Perm.sign σ : ℤ) : ℂ) *
                ∏ c : Fin n, Matrix.updateRow (A z) i (Pi.single a 1) (σ c) c := by
          funext z
          rw [Matrix.det_apply]
          refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
        rw [hdet']
        refine ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun c _ => ?_)
        by_cases hσ : σ c = i
        · have hfn : (fun z => Matrix.updateRow (A z) i (Pi.single a 1) (σ c) c) =
              fun _ => (Pi.single a (1 : ℂ) : Fin n → ℂ) c :=
            funext fun z => by rw [hσ, Matrix.updateRow_self]
          rw [hfn]
          exact contDiffOn_const
        · have hfn : (fun z => Matrix.updateRow (A z) i (Pi.single a 1) (σ c) c) =
              fun z => A z (σ c) c :=
            funext fun z => congrFun (Matrix.updateRow_ne hσ) c
          rw [hfn]
          exact hA (σ c) c
      have hinv : (fun z => (A z)⁻¹ a i) = fun z => ((A z).det)⁻¹ * (A z).adjugate a i := by
        funext z
        simp [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
      rw [hinv]
      exact (hdet.inv fun z hz => (hL_ortho_W z hz).det_frameMatrix_ne_zero).mul hadj
    have heq_om : om a = fun z => ∑ i : Fin n, (A z)⁻¹ a i •
        (WithLp.toLp 2 (Pi.single i (1 : ℂ)) : Cn n) := by
      funext z
      apply Cn.ext
      intro i
      simp [om, C83.W9.dualCoframeAt, A, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_single i
          (fun x _ hxi => by simp [Pi.single_eq_of_ne hxi.symm]) (by simp),
        Pi.single_eq_same, mul_one]
    rw [heq_om]
    exact ContDiffOn.sum fun i _ => (hentry i).smul contDiffOn_const
  · have hLz := hL_ortho_W z hz
    have hdetL : IsUnit (C87.frameMatrix (fun j => L j z)).det := hLz.det_frameMatrix_ne_zero.isUnit
    have hom_orth : C83.W9.IsOrthonormalCoframeAt (S_p.G z) (fun a => om a z) :=
      C83.W9.isOrthonormalCoframeAt_dualCoframeAt hLz
    have hdet_co : IsUnit (C83.W9.coframeMatrix (fun a => om a z)).det :=
      hom_orth.det_coframeMatrix_ne_zero.isUnit
    have hnu_pos : 0 < ((L S_p.normalIdx).apply (cplx ρ) z).re := hL_pos z (hW_ball hz)
    let nu : ℝ := ((L S_p.normalIdx).apply (cplx ρ) z).re
    have hnu_eq : (L S_p.normalIdx).apply (cplx ρ) z = (nu : ℂ) := by
      apply Complex.ext
      · rfl
      · exact hL_im z (hW_ball hz)
    have hdiff_pair : ∀ b : Fin n,
        C83.W9.covectorPair (C83.W9.delR S_p z - (nu : ℂ) • om S_p.normalIdx z) (L b z) = 0 := by
      intro b
      rw [show C83.W9.covectorPair (C83.W9.delR S_p z - (nu : ℂ) • om S_p.normalIdx z) (L b z) =
          C83.W9.covectorPair (C83.W9.delR S_p z) (L b z) -
            (nu : ℂ) * C83.W9.covectorPair (om S_p.normalIdx z) (L b z) by
        simp [C83.W9.covectorPair, Finset.sum_sub_distrib, Finset.mul_sum, sub_mul, mul_assoc]]
      have h1 : C83.W9.covectorPair (C83.W9.delR S_p z) (L b z) = (L b).apply (cplx ρ) z :=
        C83.W9.covectorPair_delCovector_vfield (L b) (cplx ρ) z
      have h2 : C83.W9.covectorPair (om S_p.normalIdx z) (L b z) =
          if S_p.normalIdx = b then 1 else 0 := by
        have hdual : L b z = C83.W9.dualFrameAt (fun a => om a z) b := by
          have := congrFun (C83.W9.dualFrameAt_dualCoframeAt hdetL) b
          exact this.symm
        rw [hdual]
        exact hom_orth.covectorPair_dualFrameAt S_p.normalIdx b
      rw [h1, h2]
      by_cases hb : b = S_p.normalIdx
      · subst hb; simp [hnu_eq]
      · have hne : S_p.normalIdx ≠ b := fun h => hb h.symm
        have htan : (L b).apply (cplx ρ) z = 0 := hL_tan b hb z (hW_ball hz)
        simp [htan, hne]
    have hdiff0 : C83.W9.delR S_p z - (nu : ℂ) • om S_p.normalIdx z = 0 := by
      let d := C83.W9.delR S_p z - (nu : ℂ) • om S_p.normalIdx z
      have hvm : Matrix.vecMul d.ofLp (C83.W9.coframeMatrix (fun a => om a z))⁻¹ = 0 := by
        ext b
        have hdual : C83.W9.dualFrameAt (fun a => om a z) b = L b z :=
          congrFun (C83.W9.dualFrameAt_dualCoframeAt hdetL) b
        have := hdiff_pair b
        rw [← hdual] at this
        simpa [Matrix.vecMul, dotProduct, C83.W9.covectorPair, C83.W9.dualFrameAt, d] using this
      have hdl : d.ofLp = 0 := by
        calc d.ofLp = Matrix.vecMul d.ofLp 1 := (Matrix.vecMul_one _).symm
          _ = Matrix.vecMul d.ofLp ((C83.W9.coframeMatrix (fun a => om a z))⁻¹ *
                C83.W9.coframeMatrix (fun a => om a z)) := by
              rw [Matrix.nonsing_inv_mul _ hdet_co]
          _ = Matrix.vecMul (Matrix.vecMul d.ofLp (C83.W9.coframeMatrix (fun a => om a z))⁻¹)
                (C83.W9.coframeMatrix (fun a => om a z)) := (Matrix.vecMul_vecMul _ _ _).symm
          _ = 0 := by rw [hvm, Matrix.zero_vecMul]
      exact Cn.ext fun i => congrFun hdl i
    have hdel_eq : C83.W9.delR S_p z = (nu : ℂ) • om S_p.normalIdx z := sub_eq_zero.mp hdiff0
    have hnorm_om : C83.W9.covectorNormAt (S_p.G z) (om S_p.normalIdx z) = 1 := by
      have h1 := hom_orth S_p.normalIdx S_p.normalIdx
      simp only [↓reduceIte, C83.W9.covectorInnerAt] at h1
      simp only [C83.W9.covectorNormAt, C87.metricNormAt, C87.metricNormSqAt, h1,
        Complex.one_re, Real.sqrt_one]
    have hnorm_eq : C83.W9.delRNorm S_p z = nu := by
      unfold C83.W9.delRNorm
      rw [hdel_eq, covectorNormAt_ofReal_smul (S_p.G z) hnu_pos.le (om S_p.normalIdx z),
        hnorm_om, mul_one]
    have hnu_c0 : (nu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnu_pos.ne'
    calc om S_p.normalIdx z
        = ((nu⁻¹ : ℝ) : ℂ) • ((nu : ℂ) • om S_p.normalIdx z) := by
            rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hnu_pos.ne',
              Complex.ofReal_one, one_smul]
      _ = ((C83.W9.delRNorm S_p z)⁻¹ : ℂ) • C83.W9.delR S_p z := by
            rw [hnorm_eq, ← hdel_eq, Complex.ofReal_inv]

private lemma sdq_dbar_finset_sum_on_open {n p r : ℕ} (S : C83.W9.Setting n) {ι : Type*}
    (s : Finset ι) (f : ι → PQForm n p r) (hf : ∀ i ∈ s, ContDiff ℝ ∞ (f i))
    {z : Cn n} (hz : z ∈ S.Ω) :
    S.dbar (fun w => ∑ i ∈ s, f i w) z = ∑ i ∈ s, S.dbar (f i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change S.dbar (0 : PQForm n p r) z = 0
    exact congrFun S.dbar_zero z
  | @insert a s ha ih =>
    have h_add : (fun w => ∑ i ∈ insert a s, f i w) = fun w => f a w + ∑ i ∈ s, f i w := by
      funext w
      exact Finset.sum_insert ha
    have h_dbar_add : S.dbar (fun w => f a w + ∑ i ∈ s, f i w) z =
        S.dbar (f a) z + S.dbar (fun w => ∑ i ∈ s, f i w) z := by
      have ha_cd : ContDiff ℝ ∞ (f a) := hf a (Finset.mem_insert_self a s)
      have hs_cd : ContDiff ℝ ∞ (fun w => ∑ i ∈ s, f i w) :=
        ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [S.dbar_eq_dbarCoord_of_mem_open _ hz, S.dbar_eq_dbarCoord_of_mem_open (f a) hz,
        S.dbar_eq_dbarCoord_of_mem_open _ hz]
      apply FormFiber.ext
      intro I J
      simp only [C87.dbarCoord, PQForm.ofCoeff, PiLp.add_apply, FormFiber.coeff]
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← mul_add]
      congr 1
      let ca := PQForm.coeff (f a) I (J.erase k.1 k.2)
      let cs := PQForm.coeff (fun w => ∑ i ∈ s, f i w) I (J.erase k.1 k.2)
      have hca_diff : DifferentiableAt ℝ ca z :=
        (((EuclideanSpace.proj (I, J.erase k.1 k.2) : FormFiber n p r →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp ha_cd).differentiable (by simp) z
      have hcs_diff : DifferentiableAt ℝ cs z :=
        (((EuclideanSpace.proj (I, J.erase k.1 k.2) : FormFiber n p r →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp hs_cd).differentiable (by simp) z
      have hadd_fn : PQForm.coeff (fun w => f a w + ∑ i ∈ s, f i w) I (J.erase k.1 k.2) = ca + cs :=
        funext fun w => by simp [ca, cs, PQForm.coeff]
      rw [hadd_fn]
      have hfd := fderiv_add hca_diff hcs_diff
      have he1 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Cn.e k.1)) hfd
      have he2 := congrArg (fun L : Cn n →L[ℝ] ℂ => L (Complex.I • Cn.e k.1)) hfd
      simp only [dzbar, dzbarDir, add_apply] at he1 he2 ⊢
      rw [he1, he2]
      ring
    rw [h_add, h_dbar_add, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma sdq_memL2Form_finset_sum {n p q : ℕ} {S : C83.W9.Setting n} {ι : Type*}
    (s : Finset ι) (f : ι → PQForm n p q)
    (hf : ∀ i ∈ s, C83.W9.MemL2Form S (f i)) :
    C83.W9.MemL2Form S (fun z => ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    change C83.W9.MemL2Form S (0 : PQForm n p q)
    exact C83.W9.MemL2Form.zero S
  | @insert a s ha ih =>
    have h_add : (fun z => ∑ i ∈ insert a s, f i z) = f a + fun z => ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [h_add]
    exact W9KohnNirenberg.memL2Form_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma sdq_l2Inner_finset_sum_left {n p q : ℕ} {S : C83.W9.Setting n} {ι : Type*}
    (s : Finset ι) (f : ι → PQForm n p q) (u : PQForm n p q)
    (hf : ∀ i ∈ s, C83.W9.MemL2Form S (f i)) (hu : C83.W9.MemL2Form S u) :
    S.l2Inner (fun z => ∑ i ∈ s, f i z) u = ∑ i ∈ s, S.l2Inner (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => exact S.l2Inner_zero_left u
  | @insert a s ha ih =>
    have h_add : (fun z => ∑ i ∈ insert a s, f i z) = f a + fun z => ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    have hs_mem : C83.W9.MemL2Form S (fun z => ∑ i ∈ s, f i z) :=
      sdq_memL2Form_finset_sum s f fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [h_add, W9KohnNirenberg.l2Inner_add_left (hf a (Finset.mem_insert_self a s)) hs_mem hu,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma sdq_ibp_smooth_vanishesNormalIntrinsic {n p r : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hr : r + 1 ≤ n) {u : PQForm n p (r + 1)}
    (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    (hu_bc : ∀ z ∈ frontier S.Ω, VanishesNormalIntrinsic S z (u z))
    {v : PQForm n p r} (hv_cd : ContDiff ℝ ∞ v) :
    S.l2Inner (S.dbar v) u = S.l2Inner v (S.vartheta u) := by
  classical
  have hcover_ex : ∀ x : Cn n, ∃ rad : ℝ, 0 < rad ∧
      (x ∈ closure S.Ω →
        (Metric.ball x rad ⊆ S.Ω) ∨
        ∃ (Vρ : Set (Cn n)) (hxV : x ∈ Vρ) (ρ : Cn n → ℝ) (hρ : IsDefiningOn S.Ω Vρ ρ)
          (hxfr : x ∈ frontier S.Ω)
          (sys : C83.W9.AdmissibleSystem (sdq_localSetting S x hxfr Vρ hxV ρ hρ)),
          Metric.ball x rad ⊆ sys.Uc) := by
    intro x
    by_cases hxcl : x ∈ closure S.Ω
    · by_cases hxΩ : x ∈ S.Ω
      · obtain ⟨rad, hrad_pos, hball⟩ := Metric.isOpen_iff.mp S.isOpen_Ω x hxΩ
        exact ⟨rad, hrad_pos, fun _ => Or.inl hball⟩
      · have hxfr : x ∈ frontier S.Ω := by
          rw [frontier, Set.mem_sdiff, S.isOpen_Ω.interior_eq]
          exact ⟨hxcl, hxΩ⟩
        obtain ⟨Vρ, hxV, ρ, hρ, sys, _⟩ := sdq_exists_admissibleSystem_at_frontier S hxfr
        obtain ⟨rad, hrad_pos, hball⟩ := Metric.isOpen_iff.mp sys.isOpen_Uc x sys.z₀_mem_Uc
        exact ⟨rad, hrad_pos, fun _ => Or.inr ⟨Vρ, hxV, ρ, hρ, hxfr, sys, hball⟩⟩
    · exact ⟨1, zero_lt_one, fun h => absurd h hxcl⟩
  choose rad hrad_pos hrad_prop using hcover_ex
  have hcov : closure S.Ω ⊆ ⋃ x ∈ closure S.Ω, Metric.ball x (rad x / 2) := by
    intro x hx
    exact Set.mem_biUnion hx (Metric.mem_ball_self (half_pos (hrad_pos x)))
  obtain ⟨s_set, hs_sub, hs_fin, hs_cov⟩ :=
    S.isCompact_closure.elim_finite_subcover_image
      (fun x _ => Metric.isOpen_ball) hcov
  let s : Finset (Cn n) := hs_fin.toFinset
  have hs_cov' : closure S.Ω ⊆ ⋃ p ∈ s, Metric.ball p (rad p / 2) := by
    simpa [s] using hs_cov
  have hs_cl : ∀ p ∈ s, p ∈ closure S.Ω := fun p hp =>
    hs_sub ((hs_fin.mem_toFinset).mp hp)
  obtain ⟨χ, π, hχ_test, _, hpart, hπ_zero⟩ :=
    CConvexGromov.Standard.KohnNirenberg.exists_bump_family s rad (fun p _ => hrad_pos p)
  let vp : Cn n → PQForm n p r := fun p z => χ p z • v z
  have hvp_cd' : ∀ p ∈ s, ContDiff ℝ ∞ (vp p) := fun p hp => (hχ_test p hp).1.smul hv_cd
  have hv_mem : C83.W9.MemL2Form S v :=
    sdq_memL2Form_of_continuousOn_closure S v hv_cd.continuous.continuousOn
  have hdv_mem : C83.W9.MemL2Form S (S.dbar v) :=
    sdq_memL2Form_of_continuousOn_closure S (S.dbar v)
      (sdq_dbar_continuousOn S (sdq_smoothOnClosureW9_of_contDiff hv_cd))
  have hu_mem : C83.W9.MemL2Form S u :=
    sdq_memL2Form_of_continuousOn_closure S u (C83.W9.SmoothOnClosureW9.continuousOn hu_sm)
  have hθu_mem : C83.W9.MemL2Form S (S.vartheta u) :=
    sdq_memL2Form_of_continuousOn_closure S (S.vartheta u) (sdq_vartheta_continuousOn S hu_sm)
  have hvp_mem : ∀ p ∈ s, C83.W9.MemL2Form S (vp p) := fun p hp =>
    sdq_memL2Form_of_continuousOn_closure S (vp p) (hvp_cd' p hp).continuous.continuousOn
  have hdvp_mem : ∀ p ∈ s, C83.W9.MemL2Form S (S.dbar (vp p)) := fun p hp =>
    sdq_memL2Form_of_continuousOn_closure S (S.dbar (vp p))
      (sdq_dbar_continuousOn S (sdq_smoothOnClosureW9_of_contDiff (hvp_cd' p hp)))
  have hsum_chi : ∀ x ∈ closure S.Ω, ∑ p ∈ s, χ p x = 1 := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (hs_cov' hx)
    have hp0 := hπ_zero p hp x hxp
    have := hpart x
    rw [hp0, zero_add] at this
    exact this
  have hv_eq_sum : (fun z => v z) =ᵐ[S.dVg.restrict S.Ω] fun z => ∑ p ∈ s, vp p z := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet]
    refine Filter.Eventually.of_forall fun z hz => ?_
    have h1 := hsum_chi z (subset_closure hz)
    have h2 : (∑ p ∈ s, vp p z) = (∑ p ∈ s, χ p z) • v z := by
      simp [vp, Finset.sum_smul]
    rw [h2, h1, one_smul]
  have hdv_eq_sum : S.dbar v =ᵐ[S.dVg.restrict S.Ω] fun z => ∑ p ∈ s, S.dbar (vp p) z := by
    rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' S.isOpen_Ω.measurableSet]
    refine Filter.Eventually.of_forall fun z hz => ?_
    obtain ⟨p₀, hp₀, hzp₀⟩ := Set.mem_iUnion₂.mp (hs_cov' (subset_closure hz))
    have hloc : v =ᶠ[𝓝 z] fun w => ∑ p ∈ s, vp p w := by
      refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hzp₀) fun w hw => ?_
      have hπ0 := hπ_zero p₀ hp₀ w hw
      have hχ1 := hpart w
      rw [hπ0, zero_add] at hχ1
      have h2 : (∑ p ∈ s, vp p w) = (∑ p ∈ s, χ p w) • v w := by
        simp [vp, Finset.sum_smul]
      dsimp only
      rw [h2, hχ1, one_smul]
    have hdb_eq : S.dbar v z = S.dbar (fun w => ∑ p ∈ s, vp p w) z := by
      rw [S.dbar_eq_dbarCoord_of_mem_open v hz, S.dbar_eq_dbarCoord_of_mem_open _ hz]
      apply FormFiber.ext
      intro I J
      simp only [C87.dbarCoord, PQForm.ofCoeff, FormFiber.coeff]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      have hloc_c : PQForm.coeff v I (J.erase k.1 k.2) =ᶠ[𝓝 z]
          PQForm.coeff (fun w => ∑ p ∈ s, vp p w) I (J.erase k.1 k.2) :=
        hloc.mono fun w hw => congrArg (fun x : FormFiber n p r => x.ofLp (I, J.erase k.1 k.2)) hw
      have hfd : fderiv ℝ (PQForm.coeff v I (J.erase k.1 k.2)) z =
          fderiv ℝ (PQForm.coeff (fun w => ∑ p ∈ s, vp p w) I (J.erase k.1 k.2)) z :=
        hloc_c.fderiv_eq
      rw [dzbar, dzbar, dzbarDir, dzbarDir, hfd]
    rw [hdb_eq, sdq_dbar_finset_sum_on_open S s vp hvp_cd' hz]
  have hp_ibp : ∀ pt ∈ s, S.l2Inner (S.dbar (vp pt)) u = S.l2Inner (vp pt) (S.vartheta u) := by
    intro pt hpt
    have hvp_p_cd : ContDiff ℝ ∞ (vp pt) := hvp_cd' pt hpt
    have hvp_p_cs : HasCompactSupport (vp pt) :=
      HasCompactSupport.of_support_subset_isCompact (hχ_test pt hpt).2.1.isCompact fun z hz => by
        by_contra hnot
        have hχ0 : χ pt z = 0 := image_eq_zero_of_notMem_tsupport hnot
        simp [vp, hχ0] at hz
    have hvp_p_ts : tsupport (vp pt) ⊆ Metric.ball pt (rad pt) := by
      refine (tsupport_smul_subset_left (χ pt) v).trans (hχ_test pt hpt).2.2
    rcases hrad_prop pt (hs_cl pt hpt) with hball_Ω | ⟨Vρ, hptV, ρ, hρ, hptfr, sys_p, hball_Uc⟩
    · have hres := interior_ibp S (Nat.succ_pos r)
        (by simpa using hu_sm.contDiffOn_inter) hvp_p_cd hvp_p_cs (hvp_p_ts.trans hball_Ω)
      simpa [S.dbarPred_succ] using hres
    · let S_p := sdq_localSetting S pt hptfr Vρ hptV ρ hρ
      have hK_comp : IsCompact (tsupport (χ pt) ∩ closure S.Ω) :=
        (hχ_test pt hpt).2.1.isCompact.inter_right isClosed_closure
      have hK_sub : tsupport (χ pt) ∩ closure S.Ω ⊆ sys_p.Uc ∩ closure S_p.Ω := by
        intro z hz
        exact ⟨hball_Uc ((hχ_test pt hpt).2.2 hz.1), hz.2⟩
      have hvp_van : ∀ z ∈ closure S_p.Ω, z ∉ tsupport (χ pt) ∩ closure S.Ω → vp pt z = 0 := by
        intro z hzΩ hnotK
        have hnot_ts : z ∉ tsupport (χ pt) := fun hm => hnotK ⟨hm, hzΩ⟩
        have hχ0 : χ pt z = 0 := image_eq_zero_of_notMem_tsupport hnot_ts
        simp [vp, hχ0]
      have hu_sm_loc : C83.W9.SmoothUpToBoundaryW9 S_p.Ω sys_p.Uc u :=
        hu_sm.mono_open (Set.subset_univ _)
      have hvp_sm_loc : C83.W9.SmoothUpToBoundaryW9 S_p.Ω sys_p.Uc (vp pt) :=
        (sdq_smoothOnClosureW9_of_contDiff hvp_p_cd).mono_open (Set.subset_univ _)
      have hgreen := green_of_admissibleSystem S_p sys_p hp hr sys_p.isOpen_Uc Set.Subset.rfl
        hvp_sm_loc hu_sm_loc (tsupport (χ pt) ∩ closure S.Ω) hK_comp hK_sub (Or.inl hvp_van)
      have hbdry0 : (∫ x' : C87.TangentialSpace (2 * n - 1),
          ∑ a : FormIdx n p (r + 1), ∑ b : FormIdx n p r,
            (sys_p.aFn (x', 0) : ℂ) * chartS1 n p r a b *
              C83.W9.tildeCoeff sys_p (vp pt) b.1 b.2 (x', 0) *
              conj (C83.W9.tildeCoeff sys_p u a.1 a.2 (x', 0)) *
              (sys_p.tildeKappa (x', 0) : ℂ)) = 0 := by
        have hfun0 : ∀ x' : C87.TangentialSpace (2 * n - 1),
            (∑ a : FormIdx n p (r + 1), ∑ b : FormIdx n p r,
              (sys_p.aFn (x', 0) : ℂ) * chartS1 n p r a b *
                C83.W9.tildeCoeff sys_p (vp pt) b.1 b.2 (x', 0) *
                conj (C83.W9.tildeCoeff sys_p u a.1 a.2 (x', 0)) *
                (sys_p.tildeKappa (x', 0) : ℂ)) = 0 := by
          intro x'
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          by_cases hS1 : chartS1 n p r a b = 0
          · simp [hS1]
          · have ha_mem : S_p.normalIdx ∈ a.2.1 := by
              by_contra hnot
              apply hS1
              simp only [chartS1, S_p.hn, ↓reduceDIte]
              split_ifs with hcond
              · exact False.elim (hnot hcond.2.1)
              · rfl
            by_cases hy_im : (x', 0) ∈ sys_p.Ψ '' sys_p.Uc
            · obtain ⟨z, hz_Uc, hz_Ψ⟩ := hy_im
              have hz_r0 : S_p.r z = 0 := by
                rw [← sys_p.last_eq_r z hz_Uc, hz_Ψ]
              have hz_fr : z ∈ frontier S.Ω :=
                (S_p.mem_frontier_iff_of_mem_Vr (sys_p.Uc_sub_Vr hz_Uc)).mpr hz_r0
              have hu_norm := hu_bc z hz_fr S_p.r S_p.Vr (sys_p.Uc_sub_Vr hz_Uc)
                S_p.isDefining_r (fun j => sys_p.coframe j z)
                (sys_p.orthonormal_coframe z hz_Uc) (sys_p.normal_coframe z hz_Uc) a.1 a.2 ha_mem
              have htilde0 : C83.W9.tildeCoeff sys_p u a.1 a.2 (x', 0) = 0 := by
                have hy_im' : (x', 0) ∈ sys_p.Ψ '' sys_p.Uc := ⟨z, hz_Uc, hz_Ψ⟩
                have hy_le : (((x', 0) : C87.ChartSpace n).2 : ℝ) ≤ 0 := le_rfl
                simp only [C83.W9.tildeCoeff, hy_im', hy_le, and_self, ↓reduceIte]
                rw [← hz_Ψ, sys_p.left_inv z hz_Uc]
                exact hu_norm
              simp [htilde0]
            · have hvp0 : C83.W9.tildeCoeff sys_p (vp pt) b.1 b.2 (x', 0) = 0 := by
                simp [C83.W9.tildeCoeff, hy_im]
              simp [hvp0]
        simp [hfun0]
      have hvol_eq :
          (∫ y in C87.halfSpaceOpen (2 * n - 1),
            (∑ b : FormIdx n p r, C83.W9.tildeCoeff sys_p (vp pt) b.1 b.2 y *
              conj (evalChartD2 S_p sys_p (chartData S_p sys_p p (r + 1))
                (fun a => C83.W9.tildeCoeff sys_p u a.1 a.2) b y)) *
              (sys_p.tildeKappa y : ℂ)) =
          ∫ y in C87.halfSpaceOpen (2 * n - 1),
            (∑ b : FormIdx n p r, C83.W9.tildeCoeff sys_p (vp pt) b.1 b.2 y *
              conj (C83.W9.tildeCoeff sys_p (S_p.vartheta u) b.1 b.2 y)) *
              (sys_p.tildeKappa y : ℂ) := by
        refine setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet fun y hyH => ?_
        by_cases hyO : y ∈ sys_p.Ψ '' (sys_p.Uc ∩ S_p.Ω)
        · congr 1
          refine Finset.sum_congr rfl fun b _ => ?_
          congr 2
          exact (evalChartD2_eq_tildeCoeff_vartheta S_p sys_p hp hr hu_sm hyO b).symm
        · have hyNotUc : y ∉ sys_p.Ψ '' sys_p.Uc := by
            rintro ⟨z, hz_Uc, rfl⟩
            apply hyO
            refine ⟨z, ⟨hz_Uc, ?_⟩, rfl⟩
            change (sys_p.Ψ z).2 < 0 at hyH
            rw [sys_p.last_eq_r z hz_Uc] at hyH
            exact (S_p.isDefining_r.mem_iff z (sys_p.Uc_sub_Vr hz_Uc)).mpr hyH
          have hsum0 : ∀ G : FormIdx n p r → ℂ,
              (∑ b : FormIdx n p r, C83.W9.tildeCoeff sys_p (vp pt) b.1 b.2 y * conj (G b)) = 0 :=
            fun G => Finset.sum_eq_zero fun b _ => by simp [C83.W9.tildeCoeff, hyNotUc]
          rw [hsum0 _, hsum0 _]
      have hpull := l2Inner_pullback_chart S_p sys_p sys_p.isOpen_Uc Set.Subset.rfl
        (vp pt) (S_p.vartheta u)
        (fun z hzΩ hzUc => by
          have hznotK : z ∉ tsupport (χ pt) ∩ closure S.Ω := fun hm => hzUc (hK_sub hm).1
          rw [hvp_van z (subset_closure hzΩ) hznotK]
          simp [C83.W9.Setting.fiberInner])
        (fun y _ hyUc => by
          have hsum0 : (∑ b : FormIdx n p r, C83.W9.tildeCoeff sys_p (vp pt) b.1 b.2 y *
              conj (C83.W9.tildeCoeff sys_p (S_p.vartheta u) b.1 b.2 y)) = 0 :=
            Finset.sum_eq_zero fun b _ => by simp [C83.W9.tildeCoeff, hyUc]
          rw [hsum0, zero_mul])
      change S_p.l2Inner (S_p.dbar (vp pt)) u = S_p.l2Inner (vp pt) (S_p.vartheta u)
      rw [hgreen, hbdry0, add_zero, hvol_eq, ← hpull]
  calc S.l2Inner (S.dbar v) u
      = S.l2Inner (fun z => ∑ p ∈ s, S.dbar (vp p) z) u :=
        W9KohnNirenberg.l2Inner_congr_left hdv_eq_sum
    _ = ∑ p ∈ s, S.l2Inner (S.dbar (vp p)) u :=
        sdq_l2Inner_finset_sum_left s (fun p => S.dbar (vp p)) u hdvp_mem hu_mem
    _ = ∑ p ∈ s, S.l2Inner (vp p) (S.vartheta u) :=
        Finset.sum_congr rfl hp_ibp
    _ = S.l2Inner (fun z => ∑ p ∈ s, vp p z) (S.vartheta u) :=
        (sdq_l2Inner_finset_sum_left s vp (S.vartheta u) hvp_mem hθu_mem).symm
    _ = S.l2Inner v (S.vartheta u) :=
        W9KohnNirenberg.l2Inner_congr_left hv_eq_sum.symm

private lemma sdq_fiberInner_norm_le {n p s : ℕ} (S : C83.W9.Setting n) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁)
    (hc : ∀ z ∈ closure S.Ω, ∀ f : FormFiber n p s,
      c₁ * ‖f‖ ^ 2 ≤ S.fiberNormSq z f ∧ S.fiberNormSq z f ≤ c₂ * ‖f‖ ^ 2)
    (hc₂ : 0 ≤ c₂) {z : Cn n} (hz : z ∈ S.Ω) (x y : FormFiber n p s) :
    ‖S.fiberInner z x y‖ ≤ c₂ * ‖x‖ * ‖y‖ := by
  have hz_Nhd : z ∈ S.Nhd := S.sub_Nhd hz
  have hG := S.posDef_G z hz_Nhd
  have hGh := S.isHermitian_G hz_Nhd
  by_cases hy0 : y = 0
  · subst hy0
    have hi0 : S.fiberInner z x 0 = 0 := by
      have h0 := C87.fiberMetricInner_smul_right (S.G z) 0 x 0
      simp only [C83.W9.Setting.fiberInner, zero_smul, map_zero, zero_mul] at h0 ⊢
      exact h0
    rw [hi0, norm_zero]
    positivity
  · have hQy_pos : 0 < S.fiberNormSq z y :=
      lt_of_lt_of_le (mul_pos hc₁ (pow_pos (norm_pos_iff.mpr hy0) 2))
        (hc z (subset_closure hz) y).1
    by_cases hB0 : S.fiberInner z x y = 0
    · rw [hB0, norm_zero]
      positivity
    · let r : ℝ := ‖S.fiberInner z x y‖
      have hr_pos : 0 < r := norm_pos_iff.mpr hB0
      let θ : ℂ := conj (S.fiberInner z x y) / (r : ℂ)
      let t : ℝ := r / S.fiberNormSq z y
      have hθ_conj : θ * conj θ = 1 := by
        simp only [θ, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
        have hr_c0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        rw [div_mul_div_comm, Complex.conj_mul', sq, div_self (mul_ne_zero hr_c0 hr_c0)]
      have hθB : θ * S.fiberInner z x y = (r : ℂ) := by
        simp only [θ, div_mul_eq_mul_div, Complex.conj_mul', sq]
        have hr_c0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
        rw [mul_div_cancel_right₀ _ hr_c0]
      have hquad : 0 ≤ S.fiberNormSq z (θ • x - (t : ℂ) • y) :=
        C87.fiberMetricNormSq_nonneg hG _
      have hexp : S.fiberInner z (θ • x - (t : ℂ) • y) (θ • x - (t : ℂ) • y) =
          (θ * conj θ) * S.fiberInner z x x - (t : ℂ) * (θ * S.fiberInner z x y) -
            (t : ℂ) * conj (θ * S.fiberInner z x y) +
            ((t * t : ℝ) : ℂ) * S.fiberInner z y y := by
        unfold C83.W9.Setting.fiberInner
        rw [C87.fiberMetricInner_sub_left, C87.fiberMetricInner_sub_right,
          C87.fiberMetricInner_sub_right, C87.fiberMetricInner_smul_left,
          C87.fiberMetricInner_smul_right, C87.fiberMetricInner_smul_left,
          C87.fiberMetricInner_smul_right, C87.fiberMetricInner_smul_left,
          C87.fiberMetricInner_smul_right, C87.fiberMetricInner_smul_left,
          C87.fiberMetricInner_smul_right, C87.fiberMetricInner_symm hGh x y]
        simp only [Complex.conj_ofReal, map_mul, Complex.ofReal_mul]
        ring
      have hre : S.fiberNormSq z (θ • x - (t : ℂ) • y) =
          S.fiberNormSq z x - 2 * t * r + t ^ 2 * S.fiberNormSq z y := by
        change (S.fiberInner z (θ • x - (t : ℂ) • y) (θ • x - (t : ℂ) • y)).re = _
        rw [hexp, hθ_conj, one_mul, hθB, Complex.conj_ofReal]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
        change S.fiberNormSq z x - t * r - t * r + t * t * S.fiberNormSq z y =
          S.fiberNormSq z x - 2 * t * r + t ^ 2 * S.fiberNormSq z y
        ring
      have hcalc : r ^ 2 ≤ S.fiberNormSq z x * S.fiberNormSq z y := by
        have h0 : 0 ≤ S.fiberNormSq z x - 2 * t * r + t ^ 2 * S.fiberNormSq z y := hre ▸ hquad
        have h1 : 2 * t * r - t ^ 2 * S.fiberNormSq z y = r ^ 2 / S.fiberNormSq z y := by
          simp only [t]; field_simp [hQy_pos.ne']; ring
        have h2 : r ^ 2 / S.fiberNormSq z y ≤ S.fiberNormSq z x := by linarith
        exact (div_le_iff₀ hQy_pos).mp h2
      have hsq_le : r ^ 2 ≤ (c₂ * ‖x‖ * ‖y‖) ^ 2 := by
        calc r ^ 2 ≤ S.fiberNormSq z x * S.fiberNormSq z y := hcalc
          _ ≤ (c₂ * ‖x‖ ^ 2) * (c₂ * ‖y‖ ^ 2) :=
              mul_le_mul (hc z (subset_closure hz) x).2 (hc z (subset_closure hz) y).2
                hQy_pos.le (mul_nonneg hc₂ (sq_nonneg _))
          _ = (c₂ * ‖x‖ * ‖y‖) ^ 2 := by ring
      exact le_of_sq_le_sq hsq_le (by positivity)

private lemma sdq_l2Inner_sub_left {n p s : ℕ} {S : C83.W9.Setting n}
    {f₁ f₂ w : PQForm n p s}
    (hf₁ : C83.W9.MemL2Form S f₁) (hf₂ : C83.W9.MemL2Form S f₂) (hw : C83.W9.MemL2Form S w) :
    S.l2Inner (f₁ - f₂) w = S.l2Inner f₁ w - S.l2Inner f₂ w := by
  have heq : f₁ - f₂ = f₁ + ((-1 : ℂ) • f₂) := by
    funext z; simp [sub_eq_add_neg]
  have hneg : C83.W9.MemL2Form S ((-1 : ℂ) • f₂) := by
    have heq' : (-1 : ℂ) • f₂ = -f₂ := by funext z; simp
    rw [heq']
    exact W9KohnNirenberg.memL2Form_neg hf₂
  rw [heq, W9KohnNirenberg.l2Inner_add_left hf₁ hneg hw, S.l2Inner_smul_left (-1)]
  ring

private lemma sdq_l2Inner_tendsto_of_euclidL2 {n p s : ℕ} (S : C83.W9.Setting n)
    {f_m : ℕ → PQForm n p s} {f w : PQForm n p s}
    (hfm_mem : ∀ m, C83.W9.MemL2Form S (f_m m)) (hf_mem : C83.W9.MemL2Form S f)
    (hw_mem : C83.W9.MemL2Form S w)
    (hten : Filter.Tendsto (fun m => ∫ z in S.Ω, ‖f_m m z - f z‖ ^ 2) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun m => S.l2Inner (f_m m) w) Filter.atTop (𝓝 (S.l2Inner f w)) := by
  obtain ⟨κ₀, κ₁, hκ₀, hκ₀₁, hκ⟩ := W9KohnNirenberg.kappa_bounds_closure S
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hc⟩ := W9KohnNirenberg.fiberNormSq_bounds_closure S p s
  have hκ₁_pos : 0 < κ₁ := lt_of_lt_of_le hκ₀ hκ₀₁
  have hc₂_pos : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  let C : ℝ := κ₁ * c₂
  have hC_pos : 0 < C := mul_pos hκ₁_pos hc₂_pos
  have hw_eu := (W9KohnNirenberg.memL2Form_iff_memEuclidL2Form S w).mp hw_mem
  let Iw : ℝ := ∫ z in S.Ω, ‖w z‖ ^ 2
  have hIw_nn : 0 ≤ Iw := MeasureTheory.integral_nonneg fun z => sq_nonneg _
  have hdVg_eq : S.dVg.restrict S.Ω =
      (volume.restrict S.Ω).withDensity (fun z => ENNReal.ofReal (S.kappa z)) := by
    unfold C83.W9.Setting.dVg
    exact MeasureTheory.restrict_withDensity S.isOpen_Ω.measurableSet _
  have hκ_aem : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S.Ω) :=
    ((S.continuousOn_kappa_closure.mono subset_closure).aemeasurable S.isOpen_Ω.measurableSet).ennreal_ofReal
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * C * (Iw + 1))
  have hδ_pos : 0 < δ := by positivity
  have hε2 : 0 < ε / (2 * C * δ⁻¹) := by positivity
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hten) (ε / (2 * C * δ⁻¹)) hε2
  refine ⟨N, fun m hm => ?_⟩
  have hdist_m : ∫ z in S.Ω, ‖f_m m z - f z‖ ^ 2 < ε / (2 * C * δ⁻¹) := by
    have hnn : 0 ≤ ∫ z in S.Ω, ‖f_m m z - f z‖ ^ 2 :=
      MeasureTheory.integral_nonneg fun z => sq_nonneg _
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hN m hm
  have hsub_mem : C83.W9.MemL2Form S (f_m m - f) :=
    W9KohnNirenberg.memL2Form_sub (hfm_mem m) hf_mem
  have hsub_eu := (W9KohnNirenberg.memL2Form_iff_memEuclidL2Form S (f_m m - f)).mp hsub_mem
  have hint_fi : IntegrableOn (fun z => S.fiberInner z ((f_m m - f) z) (w z)) S.Ω S.dVg :=
    W9KohnNirenberg.integrableOn_fiberInner_of_memL2Form hsub_mem hw_mem
  have h_norm_le : ‖S.l2Inner (f_m m) w - S.l2Inner f w‖ ≤
      ∫ z in S.Ω, ‖S.fiberInner z ((f_m m - f) z) (w z)‖ ∂S.dVg := by
    rw [← sdq_l2Inner_sub_left (hfm_mem m) hf_mem hw_mem]
    exact MeasureTheory.norm_integral_le_integral_norm _
  have hfi_aem : AEStronglyMeasurable (fun z => S.fiberInner z ((f_m m - f) z) (w z))
      (volume.restrict S.Ω) := by
    have hinv : ∀ j k : Fin n,
        AEStronglyMeasurable (fun z : Cn n => (S.G z)⁻¹ j k) (volume.restrict S.Ω) := fun j k =>
      (((S.contDiffOn_inv_G j k).mono S.sub_Nhd).continuousOn).aestronglyMeasurable
        S.isOpen_Ω.measurableSet
    have hfn : (fun z => S.fiberInner z ((f_m m - f) z) (w z)) =
        fun z => ∑ I : MultiIdx n p, ∑ I' : MultiIdx n p,
          ∑ J : MultiIdx n s, ∑ J' : MultiIdx n s,
            (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det *
              (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det *
              PQForm.coeff (f_m m - f) I J z * conj (PQForm.coeff w I' J' z) := rfl
    rw [hfn]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun I _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun I' _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun J _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun J' _ => ?_
    have hd1 : AEStronglyMeasurable
        (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det)
        (volume.restrict S.Ω) := by
      have hdet : (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin p, (S.G z)⁻¹ (I'.toTuple k) (I.toTuple (σ k)) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ =>
        aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun k _ => hinv _ _)
    have hd2 : AEStronglyMeasurable
        (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det)
        (volume.restrict S.Ω) := by
      have hdet : (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin s, (S.G z)⁻¹ (J.toTuple (σ k)) (J'.toTuple k) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [hdet]
      exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun σ _ =>
        aestronglyMeasurable_const.mul (Finset.aestronglyMeasurable_fun_prod Finset.univ fun k _ => hinv _ _)
    have hc1 : AEStronglyMeasurable (PQForm.coeff (f_m m - f) I J) (volume.restrict S.Ω) :=
      ((EuclideanSpace.proj (I, J) : FormFiber n p s →L[ℂ] ℂ).continuous).comp_aestronglyMeasurable
        hsub_eu.1
    have hc2 : AEStronglyMeasurable (fun z => conj (PQForm.coeff w I' J' z))
        (volume.restrict S.Ω) :=
      Complex.conjCLE.continuous.comp_aestronglyMeasurable
        (((EuclideanSpace.proj (I', J') : FormFiber n p s →L[ℂ] ℂ).continuous).comp_aestronglyMeasurable
          hw_eu.1)
    exact ((hd1.mul hd2).mul hc1).mul hc2
  let rhs : Cn n → ℝ := fun z => C * (δ⁻¹ * ‖(f_m m - f) z‖ ^ 2 + δ * ‖w z‖ ^ 2)
  have hrhs_int : IntegrableOn rhs S.Ω volume :=
    ((hsub_eu.2.const_mul δ⁻¹).add (hw_eu.2.const_mul δ)).const_mul C
  have hrhs_nn : ∀ z, 0 ≤ rhs z := fun z => by positivity
  have h_lin_le : (∫⁻ z in S.Ω, ENNReal.ofReal ‖S.fiberInner z ((f_m m - f) z) (w z)‖ ∂S.dVg) ≤
      ENNReal.ofReal (∫ z in S.Ω, rhs z) := by
    have h_eq1 : (∫⁻ z in S.Ω, ENNReal.ofReal ‖S.fiberInner z ((f_m m - f) z) (w z)‖ ∂S.dVg) =
        ∫⁻ z in S.Ω, ENNReal.ofReal (S.kappa z) *
          ENNReal.ofReal ‖S.fiberInner z ((f_m m - f) z) (w z)‖ := by
      rw [hdVg_eq, MeasureTheory.lintegral_withDensity_eq_lintegral_mul₀ hκ_aem
        hfi_aem.norm.aemeasurable.ennreal_ofReal]
      rfl
    have h_eq2 : ENNReal.ofReal (∫ z in S.Ω, rhs z) = ∫⁻ z in S.Ω, ENNReal.ofReal (rhs z) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hrhs_int
        (Filter.Eventually.of_forall hrhs_nn)]
    rw [h_eq1, h_eq2]
    refine MeasureTheory.lintegral_mono_ae ?_
    filter_upwards [MeasureTheory.ae_restrict_mem S.isOpen_Ω.measurableSet] with z hz
    have hκz := hκ z (subset_closure hz)
    have hfib := sdq_fiberInner_norm_le S hc₁ hc hc₂_pos.le hz ((f_m m - f) z) (w z)
    have hamgm : ‖(f_m m - f) z‖ * ‖w z‖ ≤ δ⁻¹ * ‖(f_m m - f) z‖ ^ 2 + δ * ‖w z‖ ^ 2 := by
      let a := ‖(f_m m - f) z‖
      let b := ‖w z‖
      change a * b ≤ δ⁻¹ * a ^ 2 + δ * b ^ 2
      have ha : 0 ≤ a := norm_nonneg _
      have hb : 0 ≤ b := norm_nonneg _
      by_cases h : a ≤ δ * b
      · have h1 : a * b ≤ (δ * b) * b := mul_le_mul_of_nonneg_right h hb
        have h2 : (δ * b) * b = δ * b ^ 2 := by ring
        linarith [mul_nonneg (inv_nonneg.mpr hδ_pos.le) (sq_nonneg a)]
      · have hlt : δ * b < a := lt_of_not_ge h
        have h1 : b ≤ δ⁻¹ * a := (le_inv_mul_iff₀ hδ_pos).mpr (mul_comm b δ ▸ hlt.le)
        have h2 : a * b ≤ a * (δ⁻¹ * a) := mul_le_mul_of_nonneg_left h1 ha
        have h3 : a * (δ⁻¹ * a) = δ⁻¹ * a ^ 2 := by ring
        linarith [mul_nonneg hδ_pos.le (sq_nonneg b)]
    rw [← ENNReal.ofReal_mul (lt_of_lt_of_le hκ₀ hκz.1).le]
    apply ENNReal.ofReal_le_ofReal
    calc S.kappa z * ‖S.fiberInner z ((f_m m - f) z) (w z)‖
        ≤ κ₁ * (c₂ * ‖(f_m m - f) z‖ * ‖w z‖) :=
          mul_le_mul hκz.2 hfib (norm_nonneg _) hκ₁_pos.le
      _ = C * (‖(f_m m - f) z‖ * ‖w z‖) := by simp [C, mul_assoc]
      _ ≤ C * (δ⁻¹ * ‖(f_m m - f) z‖ ^ 2 + δ * ‖w z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hamgm hC_pos.le
  have hint_norm : IntegrableOn (fun z => ‖S.fiberInner z ((f_m m - f) z) (w z)‖) S.Ω S.dVg :=
    hint_fi.norm
  have h_ofReal_int : ENNReal.ofReal (∫ z in S.Ω, ‖S.fiberInner z ((f_m m - f) z) (w z)‖ ∂S.dVg) =
      ∫⁻ z in S.Ω, ENNReal.ofReal ‖S.fiberInner z ((f_m m - f) z) (w z)‖ ∂S.dVg :=
    MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_norm
      (Filter.Eventually.of_forall fun z => norm_nonneg _)
  have h_int_le : ∫ z in S.Ω, ‖S.fiberInner z ((f_m m - f) z) (w z)‖ ∂S.dVg ≤
      ∫ z in S.Ω, rhs z := by
    have hof := h_ofReal_int ▸ h_lin_le
    exact (ENNReal.ofReal_le_ofReal_iff (MeasureTheory.integral_nonneg hrhs_nn)).mp hof
  have hrhs_eval : ∫ z in S.Ω, rhs z =
      C * (δ⁻¹ * (∫ z in S.Ω, ‖f_m m z - f z‖ ^ 2) + δ * Iw) := by
    simp only [rhs, MeasureTheory.integral_const_mul]
    congr 1
    rw [MeasureTheory.integral_add (hsub_eu.2.const_mul δ⁻¹) (hw_eu.2.const_mul δ),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    rfl
  have hterm1 : C * δ⁻¹ * (∫ z in S.Ω, ‖f_m m z - f z‖ ^ 2) < ε / 2 := by
    have hpos : 0 < 2 * C * δ⁻¹ := by positivity
    calc C * δ⁻¹ * (∫ z in S.Ω, ‖f_m m z - f z‖ ^ 2)
        < C * δ⁻¹ * (ε / (2 * C * δ⁻¹)) :=
          mul_lt_mul_of_pos_left hdist_m (mul_pos hC_pos (inv_pos.mpr hδ_pos))
      _ = ε / 2 := by field_simp [hC_pos.ne', hδ_pos.ne']
  have hterm2 : C * (δ * Iw) < ε / 2 := by
    have hlt : Iw < Iw + 1 := by linarith
    have hcIw : 0 < Iw + 1 := by positivity
    calc C * (δ * Iw)
        = (C * (ε / (2 * C * (Iw + 1)))) * Iw := by simp [δ, mul_assoc]
      _ = (ε / 2) * (Iw / (Iw + 1)) := by field_simp [hC_pos.ne']
      _ < (ε / 2) * 1 := by
          apply mul_lt_mul_of_pos_left _ (half_pos hε)
          rw [div_lt_one hcIw]
          exact hlt
      _ = ε / 2 := mul_one _
  rw [Complex.dist_eq]
  calc ‖S.l2Inner (f_m m) w - S.l2Inner f w‖
      ≤ ∫ z in S.Ω, ‖S.fiberInner z ((f_m m - f) z) (w z)‖ ∂S.dVg := h_norm_le
    _ ≤ ∫ z in S.Ω, rhs z := h_int_le
    _ = C * δ⁻¹ * (∫ z in S.Ω, ‖f_m m z - f z‖ ^ 2) + C * (δ * Iw) := by
        rw [hrhs_eval]; ring
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

private lemma sdq_cast_coeff {n p r' r : ℕ} (hr : r' = r) (v : PQForm n p r')
    (I : MultiIdx n p) (K : MultiIdx n r) (K' : MultiIdx n r') (hK : K.1 = K'.1) (z : Cn n) :
    PQForm.coeff (hr ▸ v) I K z = PQForm.coeff v I K' z := by
  subst hr
  have h : K = K' := Subtype.ext hK
  subst h
  rfl

private lemma sdq_isDbarStar_succ {n p r : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hrn : r + 1 ≤ n) {u : PQForm n p (r + 1)}
    (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    (hu_bc : ∀ z ∈ frontier S.Ω, VanishesNormalIntrinsic S z (u z))
    (hu_mem : C83.W9.MemL2Form S u) (hθu_mem : C83.W9.MemL2Form S (S.vartheta u))
    (v : PQForm n p r) (g : PQForm n p (r + 1))
    (hv_wdb : C83.W9.IsWeakDbar S v g) :
    S.l2Inner g u = S.l2Inner v (S.vartheta u) := by
  obtain ⟨hv_mem, hg_mem, hv_eq⟩ := hv_wdb
  have hv_eu := (W9KohnNirenberg.memL2Form_iff_memEuclidL2Form S v).mp hv_mem
  have hg_eu := (W9KohnNirenberg.memL2Form_iff_memEuclidL2Form S g).mp hg_mem
  have hweak_on : ∀ I₀ : MultiIdx n p,
      Catlin.Standard.DbarTheory.IsWeakDbarOn S.Ω (fun I => PQForm.coeff v I₀ I)
        (fun J z => koszulSign p * PQForm.coeff g I₀ J z) := by
    intro I₀
    refine ⟨fun I => ?_, fun J => ?_, fun J ψ hψ => ?_⟩
    · rw [Catlin.Standard.DbarTheory.memLp_indicator_two_iff S.isOpen_Ω.measurableSet]
      have hm : AEStronglyMeasurable (PQForm.coeff v I₀ I) (volume.restrict S.Ω) :=
        ((EuclideanSpace.proj (I₀, I) : FormFiber n p r →L[ℂ] ℂ).continuous).comp_aestronglyMeasurable
          hv_eu.1
      refine ⟨hm, hv_eu.2.mono' (hm.norm.pow 2) ?_⟩
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hle : ‖PQForm.coeff v I₀ I z‖ ≤ ‖v z‖ := PiLp.norm_apply_le (v z) (I₀, I)
      exact sq_le_sq' (by linarith [norm_nonneg (PQForm.coeff v I₀ I z)]) hle
    · rw [Catlin.Standard.DbarTheory.memLp_indicator_two_iff S.isOpen_Ω.measurableSet]
      have hm : AEStronglyMeasurable (fun z => koszulSign p * PQForm.coeff g I₀ J z)
          (volume.restrict S.Ω) :=
        aestronglyMeasurable_const.mul
          (((EuclideanSpace.proj (I₀, J) : FormFiber n p (r + 1) →L[ℂ] ℂ).continuous).comp_aestronglyMeasurable
            hg_eu.1)
      refine ⟨hm, hg_eu.2.mono' (hm.norm.pow 2) ?_⟩
      filter_upwards with z
      rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
      have hks : ‖koszulSign p‖ = 1 := by simp [koszulSign]
      rw [hks, one_mul]
      have hle : ‖PQForm.coeff g I₀ J z‖ ≤ ‖g z‖ := PiLp.norm_apply_le (g z) (I₀, J)
      exact sq_le_sq' (by linarith [norm_nonneg (PQForm.coeff g I₀ J z)]) hle
    · have hψ' : C87.IsTestFnOn S.Ω ψ := hψ
      have hweak_ij := hv_eq I₀ J ψ hψ'
      have hks_sq : koszulSign p * koszulSign p = 1 := by
        simp only [koszulSign]
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hlhs : (∫ z in S.Ω, (koszulSign p * PQForm.coeff g I₀ J z) * ψ z) =
          koszulSign p * ∫ z in S.Ω, PQForm.coeff g I₀ J z * ψ z := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => by ring
      rw [hlhs, hweak_ij, mul_neg, ← mul_assoc, hks_sq, one_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z _ => ?_
      rw [sdq_dbarPartial_eq_dzbar]
  obtain ⟨v_m, hvm_cd, hvm_ten, hdm_ten⟩ :=
    Catlin.Standard.DbarTheory.friedrichs_pqform S.isOpen_Ω S.isBounded_Ω S.hasSmoothBoundary_Ω
      hweak_on
  have hdm_ten' : Filter.Tendsto (fun m => ∫ z in S.Ω, ‖S.dbar (v_m m) z - g z‖ ^ 2)
      Filter.atTop (𝓝 0) := by
    refine hdm_ten.congr fun m => ?_
    refine setIntegral_congr_fun S.isOpen_Ω.measurableSet fun z hz => ?_
    have heq_f : PQForm.ofCoeff (fun I₀ J z => koszulSign p *
          CConvexGromov.classicalDbarCoeff (PQForm.coeff (v_m m) I₀) J z) z =
        S.dbar (v_m m) z := by
      rw [S.dbar_eq_dbarCoord_of_mem_open (v_m m) hz]
      apply FormFiber.ext
      intro I₀ J
      simp only [PQForm.ofCoeff]
      exact sdq_classicalDbarCoeff_eq_dbarCoord (v_m m) I₀ J z
    rw [heq_f]
  have hvm_mem : ∀ m, C83.W9.MemL2Form S (v_m m) := fun m =>
    sdq_memL2Form_of_continuousOn_closure S (v_m m) (hvm_cd m).continuous.continuousOn
  have hdm_mem : ∀ m, C83.W9.MemL2Form S (S.dbar (v_m m)) := fun m =>
    sdq_memL2Form_of_continuousOn_closure S (S.dbar (v_m m))
      (sdq_dbar_continuousOn S (sdq_smoothOnClosureW9_of_contDiff (hvm_cd m)))
  have hten_L : Filter.Tendsto (fun m => S.l2Inner (S.dbar (v_m m)) u)
      Filter.atTop (𝓝 (S.l2Inner g u)) :=
    sdq_l2Inner_tendsto_of_euclidL2 S hdm_mem hg_mem hu_mem hdm_ten'
  have hten_R : Filter.Tendsto (fun m => S.l2Inner (v_m m) (S.vartheta u))
      Filter.atTop (𝓝 (S.l2Inner v (S.vartheta u))) :=
    sdq_l2Inner_tendsto_of_euclidL2 S hvm_mem hv_mem hθu_mem hvm_ten
  have hibp_m : ∀ m, S.l2Inner (S.dbar (v_m m)) u = S.l2Inner (v_m m) (S.vartheta u) := fun m =>
    sdq_ibp_smooth_vanishesNormalIntrinsic S hp hrn hu_sm hu_bc (hvm_cd m)
  exact tendsto_nhds_unique (hten_L.congr fun m => hibp_m m) hten_R

private lemma sdq_isDbarStar_of_smooth_ibp {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq : q ≤ n) {u : PQForm n p q}
    (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    (hu_bc : ∀ z ∈ frontier S.Ω, VanishesNormalIntrinsic S z (u z)) :
    C83.W9.IsDbarStar S u (S.vartheta u) := by
  refine ⟨hq, sdq_memL2Form_of_continuousOn_closure S u
    (C83.W9.SmoothOnClosureW9.continuousOn hu_sm), ?_⟩
  cases q with
  | zero =>
    exact S.vartheta_zero_deg u
  | succ r =>
    have h1r : 1 ≤ r + 1 := Nat.succ_pos r
    simp only [h1r, ↓reduceIte]
    have hθu_mem := sdq_memL2Form_of_continuousOn_closure S (S.vartheta u)
      (sdq_vartheta_continuousOn S hu_sm)
    have hu_mem := sdq_memL2Form_of_continuousOn_closure S u
      (C83.W9.SmoothOnClosureW9.continuousOn hu_sm)
    refine ⟨hθu_mem, fun v g hv_wdb => ?_⟩
    let v' : PQForm n p r := v
    have hv'_wdb : C83.W9.IsWeakDbar S v' g := by
      rcases hv_wdb with ⟨hv_mem, hg_mem, hv_eq⟩
      refine ⟨hv_mem, hg_mem, fun I J ψ hψ => ?_⟩
      rw [hv_eq I J ψ hψ]
      congr 2
    exact sdq_isDbarStar_succ S hp hq hu_sm hu_bc hu_mem hθu_mem v' g hv'_wdb

end SmoothDomQHelpers

theorem smooth_with_vanishesNormalIntrinsic_mem_domQ {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq : q ≤ n) {u : PQForm n p q}
    (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    (hu_bc : ∀ z ∈ frontier S.Ω, VanishesNormalIntrinsic S z (u z)) :
    u ∈ C83.W9.DomQ S p q ∧ C83.W9.IsWeakDbar S u (S.dbar u) ∧
      C83.W9.IsDbarStar S u (S.vartheta u) := by
  have h1 : C83.W9.IsWeakDbar S u (S.dbar u) := sdq_isWeakDbar_of_smoothOnClosureW9 S hu_sm
  have h2 : C83.W9.IsDbarStar S u (S.vartheta u) := sdq_isDbarStar_of_smooth_ibp S hp hq hu_sm hu_bc
  exact ⟨⟨⟨S.dbar u, h1⟩, ⟨S.vartheta u, h2⟩⟩, h1, h2⟩

section EpsLeOneHelpers

private lemma smoothOnClosureW9_of_contDiff {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : Set (Cn n)} {f : Cn n → F} (hf : ContDiff ℝ ∞ f) :
    C83.W9.SmoothOnClosureW9 Ω f := by
  intro k
  refine ⟨(hf.of_le (by simp)).contDiffOn, hf.continuous.continuousOn, fun m _ _ => ?_⟩
  exact ⟨iteratedFDeriv ℝ m f, (hf.continuous_iteratedFDeriv (by simp)).continuousOn,
    fun _ _ => rfl⟩

private lemma metricSharp_smul {n p q : ℕ} (G : Matrix (Fin n) (Fin n) ℂ) (a : ℂ)
    (h : FormFiber n p q) :
    C83.W9.metricSharp G (a • h) = a • C83.W9.metricSharp G h := by
  apply FormFiber.ext
  intro I J
  simp only [C83.W9.metricSharp, C87.exteriorMap, FormFiber.coeff_ofCoeff, FormFiber.coeff_smul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun I' _ => Finset.sum_congr rfl fun J' _ => ?_
  ring

private lemma metricSharp_contDiffOn {n p q : ℕ} (S : C83.W9.Setting n) {U : Set (Cn n)}
    (hU : U ⊆ S.Nhd) {h : PQForm n p q} (hh : ContDiffOn ℝ ∞ h U) :
    ContDiffOn ℝ ∞ (fun z => C83.W9.metricSharp (S.G z) (h z)) U := by
  rw [show ContDiffOn ℝ ∞ (fun z => C83.W9.metricSharp (S.G z) (h z)) U ↔
      ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞
        (fun z => FormFiber.coeff (C83.W9.metricSharp (S.G z) (h z)) IJ.1 IJ.2) U from
    contDiffOn_piLp (𝕜 := ℝ) 2]
  have hinv : ∀ j k : Fin n, ContDiffOn ℝ ∞ (fun z => (S.G z)⁻¹ j k) U :=
    fun j k => (S.contDiffOn_inv_G j k).mono hU
  have hhIJ : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      ContDiffOn ℝ ∞ (PQForm.coeff h I J) U :=
    fun I J => (contDiffOn_piLp (𝕜 := ℝ) 2).mp hh (I, J)
  rintro ⟨I, J⟩
  have hdet1 : ∀ I' : MultiIdx n p, ContDiffOn ℝ ∞
      (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) U := by
    intro I'
    have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, (S.G z)⁻¹ (I.toTuple r) (I'.toTuple (σ r)) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hinv _ _)
  have hdet2 : ∀ J' : MultiIdx n q, ContDiffOn ℝ ∞
      (fun z => (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) U := by
    intro J'
    have heq : (fun z => (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin q, (S.G z)⁻¹ (J'.toTuple (σ r)) (J.toTuple r) := by
      funext z
      rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hinv _ _)
  have heq : (fun z => FormFiber.coeff (C83.W9.metricSharp (S.G z) (h z)) I J) =
      fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n q,
        PQForm.coeff h I' J' z *
          (((S.G z)⁻¹).transpose.submatrix I'.toTuple I.toTuple).det *
          (((S.G z)⁻¹).submatrix J'.toTuple J.toTuple).det := rfl
  rw [heq]
  exact ContDiffOn.sum fun I' _ => ContDiffOn.sum fun J' _ =>
    ((hhIJ I' J').mul (hdet1 I')).mul (hdet2 J')

private lemma isOpen_image_of_subset {n : ℕ} {S : C83.W9.Setting n} (sys : C83.W9.AdmissibleSystem S)
    {O : Set (Cn n)} (hO : IsOpen O) (hO_sub : O ⊆ sys.Uc) : IsOpen (sys.Ψ '' O) := by
  have heq : sys.Ψ '' O = sys.Ψ '' sys.Uc ∩ sys.Ψinv ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z, hzO, rfl⟩
      refine ⟨⟨z, hO_sub hzO, rfl⟩, ?_⟩
      change sys.Ψinv (sys.Ψ z) ∈ O
      rw [sys.left_inv z (hO_sub hzO)]
      exact hzO
    · rintro ⟨⟨z, hzUc, rfl⟩, hy⟩
      refine ⟨z, ?_, rfl⟩
      change sys.Ψinv (sys.Ψ z) ∈ O at hy
      rwa [sys.left_inv z hzUc] at hy
  rw [heq]
  exact sys.smooth_Ψinv.continuousOn.isOpen_inter_preimage sys.isOpen_image hO

private lemma sliceTangentialNormSq_eq_fourierHat {d : ℕ} (s : ℝ)
    {g : C87.TangentialSpace d → ℂ} (hsm : ContDiff ℝ ∞ g) (hcs : HasCompactSupport g) :
    C83.W9.sliceTangentialNormSq s g =
      ∫⁻ ξ : C87.TangentialSpace d,
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ s * ‖FourierSobolev.fourierHat g ξ‖ ^ 2)
          ∂(C83.W9.dbarMeasure d) := by
  classical
  let sc : SchwartzMap (C87.TangentialSpace d) ℂ := hcs.toSchwartzMap hsm
  have hg_mem : MeasureTheory.MemLp g 2 MeasureTheory.volume := sc.memLp 2 MeasureTheory.volume
  simp only [C83.W9.sliceTangentialNormSq, hg_mem, ↓reduceDIte]
  have hlp : hg_mem.toLp g = sc.toLp 2 MeasureTheory.volume :=
    MeasureTheory.Lp.ext ((hg_mem.coeFn_toLp).trans (sc.coeFn_toLp 2 MeasureTheory.volume).symm)
  have hae_v : (C87.fourier d (hg_mem.toLp g) : C87.TangentialSpace d → ℂ) =ᵐ[MeasureTheory.volume]
      fun ξ => (C87.fourierScale d : ℂ) * FourierSobolev.fourierHat g ξ := by
    rw [hlp, C87.toLp_fourierSchwartz]
    filter_upwards [(C87.fourierSchwartz d sc).coeFn_toLp 2 MeasureTheory.volume] with ξ hξ
    rw [hξ, C87.fourierSchwartz_apply_eq_integral]
    rfl
  have hscale_ne : ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (by positivity)
  have hae_db : ∀ᵐ ξ ∂(C83.W9.dbarMeasure d),
      (C87.fourier d (hg_mem.toLp g) : C87.TangentialSpace d → ℂ) ξ =
        (C87.fourierScale d : ℂ) * FourierSobolev.fourierHat g ξ := by
    rw [C83.W9.dbarMeasure, MeasureTheory.Measure.ae_ennreal_smul_measure_eq hscale_ne]
    exact hae_v
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [hae_db] with ξ hξ
  rw [C83.W9.norm_sq_fourierHatL2, hξ, norm_mul, mul_pow ‖(C87.fourierScale d : ℂ)‖,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, C87.fourierScale_sq]
  have h2pi_ne : (2 * Real.pi) ^ d ≠ 0 := by positivity
  congr 2
  rw [mul_pow, ← mul_pow, inv_pow]
  have hsq : (2 * Real.pi) ^ d * ((2 * Real.pi) ^ d)⁻¹ = 1 := mul_inv_cancel₀ h2pi_ne
  calc (2 * Real.pi) ^ d * (((2 * Real.pi) ^ d)⁻¹ * ‖FourierSobolev.fourierHat g ξ‖ ^ 2)
      = ((2 * Real.pi) ^ d * ((2 * Real.pi) ^ d)⁻¹) * ‖FourierSobolev.fourierHat g ξ‖ ^ 2 := by ring
    _ = ‖FourierSobolev.fourierHat g ξ‖ ^ 2 := by rw [hsq, one_mul]

private lemma fourierHat_modulate {d : ℕ} (ξ₀ : C87.TangentialSpace d)
    (χ : C87.TangentialSpace d → ℂ) (ξ : C87.TangentialSpace d) :
    FourierSobolev.fourierHat (fun x' => Complex.exp (Complex.I * (inner ℝ x' ξ₀ : ℂ)) * χ x') ξ =
      FourierSobolev.fourierHat χ (ξ - ξ₀) := by
  unfold FourierSobolev.fourierHat
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x' => ?_)
  dsimp only
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [inner_sub_right, Complex.ofReal_sub]
  ring

private lemma fderiv_cexp_inner {n : ℕ} (ξ₀ : C87.TangentialSpace (2 * n - 1))
    (y : C87.ChartSpace n) :
    HasFDerivAt (fun w : C87.ChartSpace n => Complex.exp (Complex.I * (inner ℝ w.1 ξ₀ : ℂ)))
      ((Complex.exp (Complex.I * (inner ℝ y.1 ξ₀ : ℂ)) •
        ((Complex.I • Complex.ofRealCLM).comp
          ((innerSL ℝ ξ₀).comp (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ))))) y := by
  let ℓ : C87.ChartSpace n →L[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM).comp
      ((innerSL ℝ ξ₀).comp (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ))
  have hℓ : (fun w : C87.ChartSpace n => Complex.exp (Complex.I * (inner ℝ w.1 ξ₀ : ℂ))) =
      fun w => Complex.exp (ℓ w) := by
    funext w
    simp [ℓ, real_inner_comm]
  have hℓ2 : Complex.exp (Complex.I * (inner ℝ y.1 ξ₀ : ℂ)) = Complex.exp (ℓ y) := by
    simp [ℓ, real_inner_comm]
  rw [hℓ, hℓ2]
  exact (ℓ.hasFDerivAt).cexp

private lemma l2NormSq_compact_bound {n p r : ℕ} (S : C83.W9.Setting n)
    {K : Set (Cn n)} (hK : IsCompact K) (hK_Ω : K ⊆ S.Ω)
    (hdVg_K : S.dVg (S.Ω ∩ K) < ⊤)
    (w : PQForm n p r) (B : ℝ) (hw_cont : ContinuousOn w K)
    (hw_zero : ∀ z ∈ S.Ω \ K, w z = 0) (hw_B : ∀ z ∈ K, S.fiberNormSq z (w z) ≤ B) :
    S.l2NormSq w ≤ B * (S.dVg (S.Ω ∩ K)).toReal := by
  unfold C83.W9.Setting.l2NormSq
  let f : Cn n → ℝ := fun z => S.fiberNormSq z (w z)
  have hf_cont : ContinuousOn f K := by
    have hK_Nhd : K ⊆ S.Nhd := hK_Ω.trans S.sub_Nhd
    have hinv : ∀ j k : Fin n, ContinuousOn (fun z => (S.G z)⁻¹ j k) K :=
      fun j k => (S.contDiffOn_inv_G j k).continuousOn.mono hK_Nhd
    have hfn : f = fun z => (∑ I : MultiIdx n p, ∑ I' : MultiIdx n p,
          ∑ J : MultiIdx n r, ∑ J' : MultiIdx n r,
            (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det *
              (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det *
              FormFiber.coeff (w z) I J * conj (FormFiber.coeff (w z) I' J')).re := rfl
    rw [hfn]
    refine Complex.reCLM.continuous.comp_continuousOn ?_
    refine continuousOn_finsetSum Finset.univ fun I _ =>
      continuousOn_finsetSum Finset.univ fun I' _ =>
      continuousOn_finsetSum Finset.univ fun J _ =>
      continuousOn_finsetSum Finset.univ fun J' _ => ?_
    have hd1 : ContinuousOn (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) K := by
      have heq : (fun z => (((S.G z)⁻¹).transpose.submatrix I.toTuple I'.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin p, (S.G z)⁻¹ (I'.toTuple k) (I.toTuple (σ k)) := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact continuousOn_finsetSum Finset.univ fun σ _ =>
        continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ => hinv _ _)
    have hd2 : ContinuousOn (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) K := by
      have heq : (fun z => (((S.G z)⁻¹).submatrix J.toTuple J'.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin r), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin r, (S.G z)⁻¹ (J.toTuple (σ k)) (J'.toTuple k) := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact continuousOn_finsetSum Finset.univ fun σ _ =>
        continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun k _ => hinv _ _)
    have hw1 : ContinuousOn (fun z => FormFiber.coeff (w z) I J) K :=
      (PiLp.continuous_apply 2 _ (I, J)).comp_continuousOn hw_cont
    have hw2 : ContinuousOn (fun z => conj (FormFiber.coeff (w z) I' J')) K :=
      Complex.conjCLE.continuous.comp_continuousOn
        ((PiLp.continuous_apply 2 _ (I', J')).comp_continuousOn hw_cont)
    exact ((hd1.mul hd2).mul hw1).mul hw2
  have hmeas1 : MeasurableSet (S.Ω ∩ K) := MeasurableSet.inter S.isOpen_Ω.measurableSet hK.measurableSet
  have hmeas2 : MeasurableSet (S.Ω \ K) := MeasurableSet.diff S.isOpen_Ω.measurableSet hK.measurableSet
  have hf_zero : Set.EqOn f 0 (S.Ω \ K) := fun z hz => by
    simp [f, hw_zero z hz, C83.W9.Setting.fiberNormSq, C87.fiberMetricNormSq_zero]
  have hint1 : MeasureTheory.IntegrableOn f (S.Ω ∩ K) S.dVg := by
    have hfinite : MeasureTheory.IsFiniteMeasure (S.dVg.restrict (S.Ω ∩ K)) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact hdVg_K⟩
    have haesm : MeasureTheory.AEStronglyMeasurable f (S.dVg.restrict (S.Ω ∩ K)) :=
      (hf_cont.mono Set.inter_subset_right).aestronglyMeasurable hmeas1
    refine (MeasureTheory.integrable_const B).mono' haesm ?_
    filter_upwards [MeasureTheory.ae_restrict_mem hmeas1] with z hz
    dsimp only [f]
    change ‖C87.fiberMetricNormSq (S.G z) (w z)‖ ≤ B
    rw [Real.norm_of_nonneg (C87.fiberMetricNormSq_nonneg (S.posDef_G z (S.sub_Nhd hz.1)) (w z))]
    exact hw_B z hz.2
  have hint2 : MeasureTheory.IntegrableOn f (S.Ω \ K) S.dVg :=
    MeasureTheory.integrableOn_zero.congr_fun hf_zero.symm hmeas2
  have hsplit : (S.Ω ∩ K) ∪ (S.Ω \ K) = S.Ω := by
    ext z; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff]; tauto
  have hdisj : Disjoint (S.Ω ∩ K) (S.Ω \ K) :=
    Disjoint.mono_left Set.inter_subset_right disjoint_sdiff_self_right
  have hint_eq : ∫ z in S.Ω, f z ∂S.dVg = ∫ z in S.Ω ∩ K, f z ∂S.dVg := by
    conv_lhs => rw [← hsplit, MeasureTheory.setIntegral_union hdisj hmeas2 hint1 hint2]
    have hz2 : ∫ z in S.Ω \ K, f z ∂S.dVg = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => hf_zero hz
    rw [hz2, add_zero]
  rw [hint_eq]
  have hconst_int : MeasureTheory.IntegrableOn (fun _ : Cn n => B) (S.Ω ∩ K) S.dVg := by
    have hfinite : MeasureTheory.IsFiniteMeasure (S.dVg.restrict (S.Ω ∩ K)) :=
      ⟨by rw [MeasureTheory.Measure.restrict_apply_univ]; exact hdVg_K⟩
    exact MeasureTheory.integrable_const B
  calc ∫ z in S.Ω ∩ K, f z ∂S.dVg
      ≤ ∫ _ in S.Ω ∩ K, B ∂S.dVg :=
        MeasureTheory.setIntegral_mono_on hint1 hconst_int hmeas1 fun z hz => hw_B z hz.2
    _ = B * (S.dVg (S.Ω ∩ K)).toReal := by
        simp only [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, smul_eq_mul]
        ring

private lemma norm_Cn_e {n : ℕ} (k : Fin n) : ‖(Cn.e k : Cn n)‖ = 1 := by
  have hsq : ‖(Cn.e k : Cn n)‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [Cn.e, hb])
      (fun hk => absurd (Finset.mem_univ k) hk)]
    simp [Cn.e]
  nlinarith only [hsq, norm_nonneg (Cn.e k : Cn n)]

private lemma norm_dzbar_le {n : ℕ} (f : Cn n → ℂ) (k : Fin n) (z : Cn n) :
    ‖dzbar k f z‖ ≤ ‖fderiv ℝ f z‖ := by
  simp only [dzbar, dzbarDir, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hn1 : ‖fderiv ℝ f z (Cn.e k)‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa [norm_Cn_e k] using (fderiv ℝ f z).le_opNorm (Cn.e k)
  have hn2 : ‖Complex.I * fderiv ℝ f z (Complex.I • Cn.e k)‖ ≤ ‖fderiv ℝ f z‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖fderiv ℝ f z (Complex.I • Cn.e k)‖
        ≤ ‖fderiv ℝ f z‖ * ‖Complex.I • (Cn.e k : Cn n)‖ := (fderiv ℝ f z).le_opNorm _
      _ = ‖fderiv ℝ f z‖ := by rw [norm_smul, Complex.norm_I, norm_Cn_e k, mul_one, mul_one]
  rw [hhalf]
  linarith only [hn1, hn2, norm_add_le (fderiv ℝ f z (Cn.e k)) (Complex.I * fderiv ℝ f z (Complex.I • Cn.e k))]

private lemma norm_dz_le {n : ℕ} (f : Cn n → ℂ) (k : Fin n) (z : Cn n) :
    ‖dz k f z‖ ≤ ‖fderiv ℝ f z‖ := by
  simp only [dz, dzDir, norm_mul]
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  have hn1 : ‖fderiv ℝ f z (Cn.e k)‖ ≤ ‖fderiv ℝ f z‖ := by
    simpa [norm_Cn_e k] using (fderiv ℝ f z).le_opNorm (Cn.e k)
  have hn2 : ‖Complex.I * fderiv ℝ f z (Complex.I • Cn.e k)‖ ≤ ‖fderiv ℝ f z‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖fderiv ℝ f z (Complex.I • Cn.e k)‖
        ≤ ‖fderiv ℝ f z‖ * ‖Complex.I • (Cn.e k : Cn n)‖ := (fderiv ℝ f z).le_opNorm _
      _ = ‖fderiv ℝ f z‖ := by rw [norm_smul, Complex.norm_I, norm_Cn_e k, mul_one, mul_one]
  rw [hhalf]
  linarith only [hn1, hn2, norm_sub_le (fderiv ℝ f z (Cn.e k)) (Complex.I * fderiv ℝ f z (Complex.I • Cn.e k))]

private lemma norm_fderiv_cexp_inner_le {n : ℕ} (ξ₀ : C87.TangentialSpace (2 * n - 1))
    (y : C87.ChartSpace n) :
    ‖fderiv ℝ (fun w : C87.ChartSpace n => Complex.exp (Complex.I * (inner ℝ w.1 ξ₀ : ℂ))) y‖ ≤ ‖ξ₀‖ := by
  rw [(fderiv_cexp_inner ξ₀ y).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  have hv1 : (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ) v = v.1 := by simp
  have hin : (innerSL ℝ ξ₀) v.1 = inner ℝ ξ₀ v.1 := by simp
  rw [hv1, hin, norm_smul, norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_I, one_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |inner ℝ ξ₀ v.1| ≤ ‖ξ₀‖ * ‖v.1‖ := abs_real_inner_le_norm ξ₀ v.1
    _ ≤ ‖ξ₀‖ * ‖v‖ := mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _)

private lemma prependBar_zero_deg {n p : ℕ} (u : PQForm n p 0) (I : MultiIdx n p) (k : Fin n)
    (K : MultiIdx n (0 - 1)) (w : Cn n) :
    PQForm.prependBar u I k K w = 0 := by
  simp only [PQForm.prependBar, FormFiber.prependBar, prependCoeff_zero]

private lemma prependBar_succ_eq {n p r : ℕ} (u : PQForm n p (r + 1))
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n ((r + 1) - 1)) :
    ∀ w, PQForm.prependBar u I k K w =
      if hk : k ∈ K.1 then 0 else wedgeSign K.1 k * PQForm.coeff u I (MultiIdx.insert k K hk) w := by
  intro w
  dsimp only [PQForm.prependBar, FormFiber.prependBar]
  rw [prependCoeff_succ]
  by_cases hk : k ∈ K.1
  · simp only [hk, ↓reduceDIte, formCoeffExt_of_mem _ hk]
  · simp only [hk, ↓reduceDIte, formCoeffExt_of_notMem _ hk]; rfl

private lemma prependBar_smul_apply {n p q : ℕ} (c : Cn n → ℂ) (u : PQForm n p q)
    (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1)) (w : Cn n) :
    PQForm.prependBar (fun z => c z • u z) I k K w = c w * PQForm.prependBar u I k K w := by
  cases q with
  | zero => rw [prependBar_zero_deg, prependBar_zero_deg, mul_zero]
  | succ r =>
    rw [prependBar_succ_eq, prependBar_succ_eq]
    by_cases hk : k ∈ K.1
    · simp [hk]
    · simp only [hk, ↓reduceDIte, PQForm.coeff, PiLp.smul_apply, smul_eq_mul]
      ring

private lemma prependBar_congr_pointwise {n p q : ℕ} {u v : PQForm n p q} {z : Cn n}
    (h : u z = v z) (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1)) :
    PQForm.prependBar u I k K z = PQForm.prependBar v I k K z := by
  simp only [PQForm.prependBar, h]

private lemma vartheta_coeff_bound {n p q : ℕ} (S : C83.W9.Setting n)
    {U : Set (Cn n)} (hU_open : IsOpen U)
    (u : PQForm n p q) (φ : Cn n → ℂ) (H₀ : PQForm n p q)
    (hH₀_sm : ContDiffOn ℝ ∞ H₀ U)
    (hφ_sm : ContDiff ℝ ∞ φ)
    (htH : ∀ w ∈ U, (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u w) = φ w • H₀ w)
    {z : Cn n} (hzU : z ∈ U)
    (Cφ MH₀ MH₁ Mfl R1 Bv1 : ℝ)
    (hφ1 : ‖φ z‖ ≤ 1) (hdφ : ‖fderiv ℝ φ z‖ ≤ Cφ * R1)
    (hMH₀ : ‖H₀ z‖ ≤ MH₀) (hMH₁ : ‖fderiv ℝ H₀ z‖ ≤ MH₁)
    (hMfl : ∀ a b : FormIdx n p (q - 1),
      ‖((S.kappa z : ℂ)⁻¹ * ((S.G z).transpose.submatrix a.1.toTuple b.1.toTuple).det *
        ((S.G z).submatrix a.2.toTuple b.2.toTuple).det)‖ ≤ Mfl)
    (hBv1 : Bv1 = (Fintype.card (FormIdx n p (q - 1)) : ℝ) * Mfl * ((n : ℝ) * (Cφ * MH₀ + MH₁)))
    (hCφ_nn : 0 ≤ Cφ) (hMH₀_nn : 0 ≤ MH₀) (hMH₁_nn : 0 ≤ MH₁) (_hMfl_nn : 0 ≤ Mfl)
    (hR1 : 1 ≤ R1) :
    ∀ b : FormIdx n p (q - 1), ‖FormFiber.coeff (S.vartheta u z) b.1 b.2‖ ≤ Bv1 * R1 := by
  classical
  let tH : PQForm n p q := fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u w)
  have htH_sm_pre : ∀ (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1)),
      PQForm.prependBar tH I k K =ᶠ[𝓝 z] fun w => φ w * PQForm.prependBar H₀ I k K w := by
    intro I k K
    filter_upwards [hU_open.mem_nhds hzU] with w hw
    exact (prependBar_congr_pointwise (htH w hw) I k K).trans (prependBar_smul_apply φ H₀ I k K w)
  have hH₀_pre_sm : ∀ (I : MultiIdx n p) (k : Fin n) (K : MultiIdx n (q - 1)),
      ContDiffOn ℝ ∞ (PQForm.prependBar H₀ I k K) U := by
    intro I k K
    cases q with
    | zero =>
      have heq : PQForm.prependBar H₀ I k K = 0 := funext fun w => prependBar_zero_deg H₀ I k K w
      rw [heq]; exact contDiffOn_const
    | succ r =>
      by_cases hk : k ∈ K.1
      · have heq : PQForm.prependBar H₀ I k K = 0 := by
          funext w; rw [prependBar_succ_eq]; simp [hk]
        rw [heq]; exact contDiffOn_const
      · let J' := MultiIdx.insert k K hk
        have heq : PQForm.prependBar H₀ I k K =
            fun w => wedgeSign K.1 k * PQForm.coeff H₀ I J' w := by
          funext w; rw [prependBar_succ_eq]; simp only [hk, ↓reduceDIte]; rfl
        rw [heq]
        exact contDiffOn_const.mul ((contDiffOn_piLp (𝕜 := ℝ) 2).mp hH₀_sm (I, J'))
  let innerF : FormFiber n p (q - 1) := FormFiber.ofCoeff fun I K =>
    -koszulSign p * ∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z
  have hinner_le : ∀ (I : MultiIdx n p) (K : MultiIdx n (q - 1)),
      ‖FormFiber.coeff innerF I K‖ ≤ ((n : ℝ) * (Cφ * MH₀ + MH₁)) * R1 := by
    intro I K
    simp only [innerF, FormFiber.coeff_ofCoeff, norm_mul, norm_neg, norm_koszulSign, one_mul]
    have hterm : ∀ k : Fin n, ‖C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z‖ ≤
        (Cφ * MH₀ + MH₁) * R1 := by
      intro k
      have heq_on : Set.EqOn (PQForm.prependBar tH I k K)
          (fun w => φ w * PQForm.prependBar H₀ I k K w) U := fun w hw =>
        (prependBar_congr_pointwise (htH w hw) I k K).trans (prependBar_smul_apply φ H₀ I k K w)
      have hcd_prod : ContDiffOn ℝ 1 (PQForm.prependBar tH I k K) U :=
        ((hφ_sm.contDiffOn.mul (hH₀_pre_sm I k K)).of_le (by simp)).congr heq_on
      rw [C83.W9.dzLim_eq_of_contDiffOn S.isOpen_Ω hU_open hcd_prod k hzU]
      have hdiff_φ : DifferentiableAt ℝ φ z := (hφ_sm.differentiable (by simp)) _
      have hdiff_pre : DifferentiableAt ℝ (PQForm.prependBar H₀ I k K) z :=
        ((hH₀_pre_sm I k K).differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hzU)
      have hfd_eq : fderiv ℝ (PQForm.prependBar tH I k K) z =
          φ z • fderiv ℝ (PQForm.prependBar H₀ I k K) z +
            PQForm.prependBar H₀ I k K z • fderiv ℝ φ z := by
        rw [(htH_sm_pre I k K).fderiv_eq]
        exact fderiv_fun_mul hdiff_φ hdiff_pre
      have hpre_norm : ‖PQForm.prependBar H₀ I k K z‖ ≤ MH₀ := by
        cases q with
        | zero => rw [prependBar_zero_deg, norm_zero]; exact hMH₀_nn
        | succ r =>
          rw [prependBar_succ_eq]
          by_cases hk : k ∈ K.1
          · simp [hk]; exact hMH₀_nn
          · simp only [hk, ↓reduceDIte, norm_mul, norm_wedgeSign, one_mul]
            exact (PiLp.norm_apply_le (H₀ z) _).trans hMH₀
      have hfpre_norm : ‖fderiv ℝ (PQForm.prependBar H₀ I k K) z‖ ≤ MH₁ := by
        cases q with
        | zero =>
          have h0 : PQForm.prependBar H₀ I k K = fun _ => 0 :=
            funext fun w => prependBar_zero_deg H₀ I k K w
          rw [h0, fderiv_const_apply, norm_zero]
          exact hMH₁_nn
        | succ r =>
          by_cases hk : k ∈ K.1
          · have hev0 : PQForm.prependBar H₀ I k K =ᶠ[𝓝 z] fun _ => 0 :=
              Filter.Eventually.of_forall fun w => by rw [prependBar_succ_eq]; simp [hk]
            rw [hev0.fderiv_eq, fderiv_const_apply, norm_zero]
            exact hMH₁_nn
          · let J' := MultiIdx.insert k K hk
            let projCLM : FormFiber n p (r + 1) →L[ℝ] ℂ :=
              { toFun := fun f => wedgeSign K.1 k * f (I, J')
                map_add' := fun f g => by simp [mul_add]
                map_smul' := fun c f => by simp [Complex.real_smul]; ring
                cont := continuous_const.mul (PiLp.continuous_apply 2 _ (I, J')) }
            have hproj_norm : ‖projCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
              change ‖wedgeSign K.1 k * f (I, J')‖ ≤ 1 * ‖f‖
              rw [norm_mul, norm_wedgeSign, one_mul, one_mul]
              exact PiLp.norm_apply_le f (I, J')
            have hev_p : PQForm.prependBar H₀ I k K =ᶠ[𝓝 z] (projCLM ∘ H₀) := by
              filter_upwards with w
              rw [prependBar_succ_eq]
              simp only [hk, ↓reduceDIte]
              rfl
            have hdiff_H₀ : DifferentiableAt ℝ H₀ z :=
              (hH₀_sm.differentiableOn (by simp)).differentiableAt (hU_open.mem_nhds hzU)
            rw [hev_p.fderiv_eq, fderiv_comp z projCLM.differentiableAt hdiff_H₀, projCLM.fderiv]
            calc ‖projCLM.comp (fderiv ℝ H₀ z)‖
                ≤ ‖projCLM‖ * ‖fderiv ℝ H₀ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * MH₁ := mul_le_mul hproj_norm hMH₁ (norm_nonneg _) zero_le_one
              _ = MH₁ := one_mul _
      have hfd_le : ‖fderiv ℝ (PQForm.prependBar tH I k K) z‖ ≤ (Cφ * MH₀ + MH₁) * R1 := by
        rw [hfd_eq]
        have hna := norm_add_le (φ z • fderiv ℝ (PQForm.prependBar H₀ I k K) z)
          (PQForm.prependBar H₀ I k K z • fderiv ℝ φ z)
        rw [norm_smul, norm_smul] at hna
        have h1' : ‖φ z‖ * ‖fderiv ℝ (PQForm.prependBar H₀ I k K) z‖ ≤ MH₁ * R1 := by
          have hle1 : ‖φ z‖ * ‖fderiv ℝ (PQForm.prependBar H₀ I k K) z‖ ≤ MH₁ := by
            calc ‖φ z‖ * ‖fderiv ℝ (PQForm.prependBar H₀ I k K) z‖
                ≤ 1 * MH₁ := mul_le_mul hφ1 hfpre_norm (norm_nonneg _) zero_le_one
              _ = MH₁ := one_mul _
          exact hle1.trans (le_mul_of_one_le_right hMH₁_nn hR1)
        have h2' : ‖PQForm.prependBar H₀ I k K z‖ * ‖fderiv ℝ φ z‖ ≤ (Cφ * MH₀) * R1 := by
          calc ‖PQForm.prependBar H₀ I k K z‖ * ‖fderiv ℝ φ z‖
              ≤ MH₀ * (Cφ * R1) := mul_le_mul hpre_norm hdφ (norm_nonneg _) hMH₀_nn
            _ = (Cφ * MH₀) * R1 := by ring
        calc ‖φ z • fderiv ℝ (PQForm.prependBar H₀ I k K) z + PQForm.prependBar H₀ I k K z • fderiv ℝ φ z‖
            ≤ MH₁ * R1 + (Cφ * MH₀) * R1 := by linarith only [hna, h1', h2']
          _ = (Cφ * MH₀ + MH₁) * R1 := by ring
      exact (norm_dz_le _ _ z).trans hfd_le
    calc ‖∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z‖
        ≤ ∑ k : Fin n, ‖C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z‖ := norm_sum_le _ _
      _ ≤ ∑ _k : Fin n, (Cφ * MH₀ + MH₁) * R1 := Finset.sum_le_sum fun k _ => hterm k
      _ = ((n : ℝ) * (Cφ * MH₀ + MH₁)) * R1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  intro b
  let F_mat : FormIdx n p (q - 1) → FormIdx n p (q - 1) → ℂ := fun a b' =>
    ((S.kappa z : ℂ)⁻¹ * ((S.G z).transpose.submatrix a.1.toTuple b'.1.toTuple).det *
      ((S.G z).submatrix a.2.toTuple b'.2.toTuple).det)
  have heq_v : FormFiber.coeff (S.vartheta u z) b.1 b.2 =
      ∑ a : FormIdx n p (q - 1), FormFiber.coeff innerF a.1 a.2 * F_mat a b := by
    change ((S.kappa z)⁻¹ : ℂ) * ∑ I' : MultiIdx n p, ∑ K' : MultiIdx n (q - 1),
        FormFiber.coeff innerF I' K' *
          ((S.G z).transpose.submatrix I'.toTuple b.1.toTuple).det *
          ((S.G z).submatrix K'.toTuple b.2.toTuple).det =
      ∑ a : MultiIdx n p × MultiIdx n (q - 1), FormFiber.coeff innerF a.1 a.2 * F_mat a b
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun I' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun K' _ => ?_
    dsimp only [F_mat]
    ring
  rw [heq_v]
  have hR1_nn : 0 ≤ R1 := zero_le_one.trans hR1
  calc ‖∑ a : FormIdx n p (q - 1), FormFiber.coeff innerF a.1 a.2 * F_mat a b‖
      ≤ ∑ a : FormIdx n p (q - 1), ‖FormFiber.coeff innerF a.1 a.2 * F_mat a b‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _a : FormIdx n p (q - 1), (((n : ℝ) * (Cφ * MH₀ + MH₁)) * R1) * Mfl := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hinner_le a.1 a.2) (hMfl a b) (norm_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hCφ_nn hMH₀_nn) hMH₁_nn)) hR1_nn)
    _ = Bv1 * R1 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hBv1]; ring

private lemma vartheta_continuousOn_of_eq {n p q : ℕ} (S : C83.W9.Setting n)
    {U K : Set (Cn n)} (hU_open : IsOpen U) (hU_Nhd : U ⊆ S.Nhd)
    (hK_U : K ⊆ U) (hK_Ω : K ⊆ S.Ω)
    (u : PQForm n p q) (φ : Cn n → ℂ) (H₀ : PQForm n p q)
    (hφ_sm : ContDiff ℝ ∞ φ) (hH₀_sm : ContDiffOn ℝ ∞ H₀ U)
    (htH : ∀ w ∈ U, (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u w) = φ w • H₀ w) :
    ContinuousOn (S.vartheta u) K := by
  let tH_loc : PQForm n p q := fun w => φ w • H₀ w
  have htH_sm : ContDiffOn ℝ ∞ tH_loc U := hφ_sm.contDiffOn.smul hH₀_sm
  have hκc : ContinuousOn (fun z => ((S.kappa z)⁻¹ : ℂ)) K :=
    ContinuousOn.inv₀
      (Complex.ofRealCLM.continuous.comp_continuousOn
        (S.continuousOn_kappa_closure.mono (hK_Ω.trans subset_closure)))
      fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (hU_Nhd (hK_U hz))).ne'
  have hflat_cd : ContDiffOn ℝ ∞ (fun z => C83.W9.metricFlat (S.G z) (FormFiber.ofCoeff fun I K' =>
      -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH_loc I k K') z)) U := by
    rw [show ContDiffOn ℝ ∞ (fun z => C83.W9.metricFlat (S.G z) (FormFiber.ofCoeff fun I K' =>
        -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH_loc I k K') z)) U ↔
        ∀ IK : FormIdx n p (q - 1), ContDiffOn ℝ ∞
          (fun z => FormFiber.coeff (C83.W9.metricFlat (S.G z) (FormFiber.ofCoeff fun I K' =>
            -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH_loc I k K') z)) IK.1 IK.2) U from
      contDiffOn_piLp (𝕜 := ℝ) 2]
    rintro ⟨I, K'⟩
    have heq_f : (fun z => FormFiber.coeff (C83.W9.metricFlat (S.G z) (FormFiber.ofCoeff fun I K'' =>
        -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH_loc I k K'') z)) I K') =
        fun z => ∑ I' : MultiIdx n p, ∑ K'' : MultiIdx n (q - 1),
          (-koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH_loc I' k K'') z) *
            ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det *
            ((S.G z).submatrix K''.toTuple K'.toTuple).det := by
      funext z; simp [C83.W9.metricFlat, C87.exteriorMap]
    rw [heq_f]
    have hGc : ∀ r c : Fin n, ContDiffOn ℝ ∞ (fun z => S.G z r c) U := fun r c =>
      (S.smooth_G r c).mono hU_Nhd
    refine ContDiffOn.sum fun I' _ => ContDiffOn.sum fun K'' _ => ?_
    have hd1 : ContDiffOn ℝ ∞ (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) U := by
      have heq' : (fun z => ((S.G z).transpose.submatrix I'.toTuple I.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin p, S.G z (I.toTuple k) (I'.toTuple (σ k)) := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq']
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hGc _ _)
    have hd2 : ContDiffOn ℝ ∞ (fun z => ((S.G z).submatrix K''.toTuple K'.toTuple).det) U := by
      have heq' : (fun z => ((S.G z).submatrix K''.toTuple K'.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin (q - 1)), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ k : Fin (q - 1), S.G z (K''.toTuple (σ k)) (K'.toTuple k) := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq']
      exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun k _ => hGc _ _)
    have hdz_c : ∀ k : Fin n, ContDiffOn ℝ ∞ (fun z => dz k (PQForm.prependBar tH_loc I' k K'') z) U := by
      intro k
      have hpre_sm : ContDiffOn ℝ ∞ (PQForm.prependBar tH_loc I' k K'') U := by
        cases q with
        | zero =>
          have h0 : PQForm.prependBar tH_loc I' k K'' = 0 :=
            funext fun w => prependBar_zero_deg tH_loc I' k K'' w
          rw [h0]; exact contDiffOn_const
        | succ r =>
          by_cases hk : k ∈ K''.1
          · have h0 : PQForm.prependBar tH_loc I' k K'' = 0 := by
              funext w; rw [prependBar_succ_eq]; simp [hk]
            rw [h0]; exact contDiffOn_const
          · let J' := MultiIdx.insert k K'' hk
            have heq' : PQForm.prependBar tH_loc I' k K'' =
                fun w => wedgeSign K''.1 k * PQForm.coeff tH_loc I' J' w := by
              funext w; rw [prependBar_succ_eq]; simp only [hk, ↓reduceDIte]; rfl
            rw [heq']
            exact contDiffOn_const.mul ((contDiffOn_piLp (𝕜 := ℝ) 2).mp htH_sm (I', J'))
      exact hpre_sm.dz hU_open k
    exact ((contDiffOn_const.mul (ContDiffOn.sum fun k _ => hdz_c k)).mul hd1).mul hd2
  have hflat_cont : ContinuousOn (fun z =>
      ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) (FormFiber.ofCoeff fun I K' =>
        -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH_loc I k K') z)) K :=
    hκc.smul (hflat_cd.continuousOn.mono hK_U)
  refine hflat_cont.congr fun z hz => ?_
  have hzU : z ∈ U := hK_U hz
  change ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) (FormFiber.ofCoeff fun I K' =>
      -koszulSign p * ∑ k : Fin n, C83.W9.dzLim S.Ω k
        (PQForm.prependBar (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u w)) I k K') z) =
    ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z) (FormFiber.ofCoeff fun I K' =>
      -koszulSign p * ∑ k : Fin n, dz k (PQForm.prependBar tH_loc I k K') z)
  congr 2; apply FormFiber.ext; intro I K'; simp only [FormFiber.coeff_ofCoeff]; congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have hcd_pre : ContDiffOn ℝ 1 (PQForm.prependBar tH_loc I k K') U := by
    cases q with
    | zero =>
      have h0 : PQForm.prependBar tH_loc I k K' = 0 := funext fun w => prependBar_zero_deg tH_loc I k K' w
      rw [h0]; exact contDiffOn_const
    | succ r =>
      by_cases hk : k ∈ K'.1
      · have h0 : PQForm.prependBar tH_loc I k K' = 0 := by
          funext w; rw [prependBar_succ_eq]; simp [hk]
        rw [h0]; exact contDiffOn_const
      · let J' := MultiIdx.insert k K' hk
        have heq' : PQForm.prependBar tH_loc I k K' =
            fun w => wedgeSign K'.1 k * PQForm.coeff tH_loc I J' w := by
          funext w; rw [prependBar_succ_eq]; simp only [hk, ↓reduceDIte]; rfl
        rw [heq']
        exact (contDiffOn_const.mul ((contDiffOn_piLp (𝕜 := ℝ) 2).mp htH_sm (I, J'))).of_le (by simp)
  have hfderiv_eq : C83.W9.fderivLim S.Ω
      (PQForm.prependBar (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u w)) I k K') z =
      fderiv ℝ (PQForm.prependBar tH_loc I k K') z := by
    refine C83.W9.fderivLim_eq_of_ext S.isOpen_Ω hU_open hcd_pre ?_ hzU (subset_closure (hK_Ω hz))
    intro w hw
    exact prependBar_congr_pointwise (htH w hw.1).symm I k K'
  change C83.W9.dzLim S.Ω k _ z = dz k (PQForm.prependBar tH_loc I k K') z
  rw [C83.W9.dzLim, hfderiv_eq]
  rfl

end EpsLeOneHelpers

theorem eps_le_one_of_subellipticOnOpen {n p q : ℕ} {S : C83.W9.Setting n}
    {sys : C83.W9.AdmissibleSystem S} {U : Set (Cn n)} {ε C : ℝ}
    (hsub : C83.W9.SubellipticOnOpen S sys U p q ε C)
    (hne : (U ∩ S.Ω).Nonempty) : ε ≤ 1 := by
  classical
  obtain ⟨hp, hq1, hqn, hε, hC, hU_open, hU_Uc, hest⟩ := hsub
  have hn1 : 1 ≤ n := hq1.trans hqn
  have hd : 0 < 2 * n - 1 := by omega
  let idx0 : Fin (2 * n - 1) := ⟨0, hd⟩
  let e₀ : C87.TangentialSpace (2 * n - 1) := EuclideanSpace.single idx0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [e₀]
    nlinarith [norm_nonneg e₀]
  let I₀ : MultiIdx n p :=
    ⟨Finset.univ.image (Fin.castLE hp), by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hp), Finset.card_fin]⟩
  let J₀ : MultiIdx n q :=
    ⟨Finset.univ.image (Fin.castLE hqn), by
      rw [Finset.card_image_of_injective _ (Fin.castLE_injective hqn), Finset.card_fin]⟩
  obtain ⟨z₀, hz₀U, hz₀Ω⟩ := hne
  have hz₀Uc : z₀ ∈ sys.Uc := hU_Uc hz₀U
  have hy₀_mem : sys.Ψ z₀ ∈ sys.Ψ '' (U ∩ S.Ω) := ⟨z₀, ⟨hz₀U, hz₀Ω⟩, rfl⟩
  have hy₀_Ω : sys.Ψ z₀ ∈ sys.Ψ '' (S.Ω ∩ sys.Uc) := ⟨z₀, ⟨hz₀Ω, hz₀Uc⟩, rfl⟩
  rw [sys.image_inter_Ω] at hy₀_Ω
  have ht₀_neg : (sys.Ψ z₀).2 < 0 := hy₀_Ω.2
  let x'₀ : C87.TangentialSpace (2 * n - 1) := (sys.Ψ z₀).1
  let t₀ : ℝ := (sys.Ψ z₀).2
  have himg_open : IsOpen (sys.Ψ '' (U ∩ S.Ω)) :=
    isOpen_image_of_subset sys (hU_open.inter S.isOpen_Ω) (Set.inter_subset_left.trans hU_Uc)
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.isOpen_iff.mp himg_open (x'₀, t₀) hy₀_mem
  let δ : ℝ := min (r₀ / 2) (-t₀ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ_lt_r₀ : δ < r₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδ_le_t₀ : δ ≤ -t₀ / 2 := min_le_right _ _
  have hbox_sub : Metric.ball x'₀ δ ×ˢ Metric.ball t₀ δ ⊆ sys.Ψ '' (U ∩ S.Ω) := by
    intro y hy
    apply hr₀_sub
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_trans hy.1 hδ_lt_r₀, lt_trans hy.2 hδ_lt_r₀⟩
  have hcl_sub : Metric.closedBall x'₀ δ ×ˢ Metric.closedBall t₀ δ ⊆ sys.Ψ '' sys.Uc := by
    intro y hy
    have hlt : y ∈ Metric.ball (x'₀, t₀) r₀ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨lt_of_le_of_lt hy.1 hδ_lt_r₀, lt_of_le_of_lt hy.2 hδ_lt_r₀⟩
    exact Set.image_mono hU_Uc (Set.image_mono Set.inter_subset_left (hr₀_sub hlt))
  obtain ⟨χ₁, hχ₁_sm, hχ₁_cs, hχ₁_supp, hχ₁_rng, V₁, _, hV₁_sub, hV₁_eq⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_ball x'₀ (r₁ := δ / 2) (r₂ := δ) (by linarith)
  obtain ⟨χ₂, hχ₂_sm, hχ₂_cs, hχ₂_supp, hχ₂_rng, V₂, _, hV₂_sub, hV₂_eq⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_ball t₀ (r₁ := δ / 2) (r₂ := δ) (by linarith)
  let K₀ : Set (C87.ChartSpace n) := tsupport χ₁ ×ˢ tsupport χ₂
  have hK₀_comp : IsCompact K₀ := hχ₁_cs.isCompact.prod hχ₂_cs.isCompact
  have hK₀_sub : K₀ ⊆ sys.Ψ '' (U ∩ S.Ω) :=
    fun y hy => hbox_sub ⟨hχ₁_supp hy.1, hχ₂_supp hy.2⟩
  have hK₀_Uc : K₀ ⊆ sys.Ψ '' sys.Uc :=
    hK₀_sub.trans (Set.image_mono (Set.inter_subset_left.trans hU_Uc))
  let K_dom : Set (Cn n) := sys.Ψinv '' K₀
  have hK_dom_comp : IsCompact K_dom :=
    hK₀_comp.image_of_continuousOn (sys.smooth_Ψinv.continuousOn.mono hK₀_Uc)
  have hK_dom_sub : K_dom ⊆ U ∩ S.Ω := by
    rintro _ ⟨y, hyK₀, rfl⟩
    obtain ⟨w, hw, hyw⟩ := hK₀_sub hyK₀
    rw [← hyw, sys.left_inv w (hU_Uc hw.1)]
    exact hw
  have hK_dom_Uc : K_dom ⊆ sys.Uc := hK_dom_sub.trans (Set.inter_subset_left.trans hU_Uc)
  have hK_dom_Ω : K_dom ⊆ S.Ω := hK_dom_sub.trans Set.inter_subset_right
  -- Base smooth frame form `E₀` on `sys.Uc`
  let E_coeff : PQForm n p q := PQForm.ofCoeff fun I' J' _ => if I' = I₀ ∧ J' = J₀ then 1 else 0
  let E₀ : PQForm n p q := fun z => if z ∈ sys.Uc then sys.ofCoeff E_coeff z else 0
  have hE₀_sm : ContDiffOn ℝ ∞ E₀ sys.Uc := by
    have hEc : ContDiffOn ℝ ∞ E_coeff sys.Uc := by
      rw [show ContDiffOn ℝ ∞ E_coeff sys.Uc ↔
          ∀ IJ : FormIdx n p q, ContDiffOn ℝ ∞ (PQForm.coeff E_coeff IJ.1 IJ.2) sys.Uc from
        contDiffOn_piLp (𝕜 := ℝ) 2]
      intro _
      exact contDiffOn_const
    exact (contDiffOn_ofCoeff sys Set.Subset.rfl hEc).congr fun z hz => by simp [E₀, hz]
  have hE₀_coeff : ∀ z ∈ sys.Uc, ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      sys.coeffIJ E₀ I J z = if I = I₀ ∧ J = J₀ then 1 else 0 := by
    intro z hz I J
    have hdet : (C87.frameMatrix fun a => sys.L a z).det ≠ 0 :=
      (sys.orthonormal_L hz).det_frameMatrix_ne_zero
    have hfc := congrArg (fun f => FormFiber.coeff f I J)
      (C87.frameCoeff_ofFrameCoeff hdet (E_coeff z))
    have hE : E₀ z = C87.ofFrameCoeff (fun a => sys.L a z) (E_coeff z) := by
      dsimp only [E₀]; rw [ite_eq_left hz]; rfl
    change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a z) (E₀ z)) I J = _
    rw [hE, hfc]
    rfl
  -- Constant bounds independent of `R`
  let χProd : C87.ChartSpace n → ℂ := fun y => (χ₁ y.1 : ℂ) * (χ₂ y.2 : ℂ)
  have hχProd_sm : ContDiff ℝ ∞ χProd :=
    (Complex.ofRealCLM.contDiff.comp (hχ₁_sm.comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp (hχ₂_sm.comp contDiff_snd))
  have hχ₁c_sm : ContDiff ℝ ∞ (fun x' => (χ₁ x' : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ₁_sm
  have hχ₁c_cs : HasCompactSupport (fun x' => (χ₁ x' : ℂ)) :=
    hχ₁_cs.comp_left Complex.ofReal_zero
  have hχ₁c_int : MeasureTheory.Integrable (fun x' => (χ₁ x' : ℂ)) :=
    hχ₁c_sm.continuous.integrable_of_hasCompactSupport hχ₁c_cs
  have hint_pos : 0 < ∫ x', χ₁ x' := by
    have hbm : MeasureTheory.Integrable χ₁ := hχ₁_sm.continuous.integrable_of_hasCompactSupport hχ₁_cs
    have hs_le : ∫ x' in Metric.ball x'₀ (δ / 2), χ₁ x' ≤ ∫ x', χ₁ x' :=
      MeasureTheory.setIntegral_le_integral hbm (Filter.Eventually.of_forall fun x' => (hχ₁_rng x').1)
    have hs_eq : ∫ x' in Metric.ball x'₀ (δ / 2), χ₁ x' = (MeasureTheory.volume (Metric.ball x'₀ (δ / 2))).toReal := by
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_ball fun x' hx' =>
        hV₁_eq x' (hV₁_sub (Metric.ball_subset_closedBall hx'))]
      rw [MeasureTheory.setIntegral_const, MeasureTheory.Measure.real_def, smul_eq_mul, mul_one]
    have hvol_pos : 0 < (MeasureTheory.volume (Metric.ball x'₀ (δ / 2))).toReal :=
      ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume x'₀ (by positivity)).ne'
        (MeasureTheory.measure_ball_lt_top).ne
    linarith
  let c₀ : ℂ := FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) 0
  have hc₀_eq : c₀ = ((∫ x', χ₁ x' : ℝ) : ℂ) := by
    simp only [c₀, FourierSobolev.fourierHat, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul]
    exact Complex.ofRealCLM.integral_comp_comm (hχ₁_sm.continuous.integrable_of_hasCompactSupport hχ₁_cs)
  have hc₀_pos : 0 < ‖c₀‖ := by
    rw [hc₀_eq, Complex.norm_of_nonneg hint_pos.le]
    exact hint_pos
  have hcont_hat : Continuous (FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ))) :=
    FourierSobolev.continuous_fourierHat hχ₁c_int
  obtain ⟨r₁, hr₁_pos, hr₁_ball⟩ :=
    Metric.continuousAt_iff.mp (hcont_hat.continuousAt (x := (0 : C87.TangentialSpace (2 * n - 1))))
      (‖c₀‖ / 2) (by positivity)
  have hhat_low : ∀ η ∈ Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁,
      ‖c₀‖ / 2 ≤ ‖FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) η‖ := by
    intro η hη
    have hd_lt : dist (FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) η) c₀ < ‖c₀‖ / 2 :=
      hr₁_ball (by simpa using hη)
    rw [dist_comm, dist_eq_norm] at hd_lt
    have htri := norm_add_le (FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) η)
      (c₀ - FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) η)
    rw [add_sub_cancel] at htri
    linarith only [hd_lt, htri]
  -- Compact bounds on `K_dom` and `K₀` for energy upper bound
  obtain ⟨Cχ, hCχ⟩ := hK₀_comp.exists_bound_of_continuousOn
    ((hχProd_sm.continuous_fderiv (by simp)).continuousOn)
  obtain ⟨CΨ, hCΨ⟩ := hK_dom_comp.exists_bound_of_continuousOn
    (((sys.smooth_Ψ.continuousOn_fderiv_of_isOpen sys.isOpen_Uc (by simp)).mono hK_dom_Uc))
  obtain ⟨ME₀, hME₀⟩ := hK_dom_comp.exists_bound_of_continuousOn (hE₀_sm.continuousOn.mono hK_dom_Uc)
  obtain ⟨ME₁, hME₁⟩ := hK_dom_comp.exists_bound_of_continuousOn
    ((hE₀_sm.continuousOn_fderiv_of_isOpen sys.isOpen_Uc (by simp)).mono hK_dom_Uc)
  let H₀ : PQForm n p q := fun w =>
    if w ∈ sys.Uc then (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (E₀ w) else 0
  have hH₀_sm : ContDiffOn ℝ ∞ H₀ sys.Uc := by
    have hs : ContDiffOn ℝ ∞ (fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (E₀ w)) sys.Uc :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.contDiffOn_kappa.mono sys.Uc_sub_Nhd)).smul
        (metricSharp_contDiffOn S sys.Uc_sub_Nhd hE₀_sm)
    exact hs.congr fun w hw => by simp [H₀, hw]
  obtain ⟨MH₀, hMH₀⟩ := hK_dom_comp.exists_bound_of_continuousOn (hH₀_sm.continuousOn.mono hK_dom_Uc)
  obtain ⟨MH₁, hMH₁⟩ := hK_dom_comp.exists_bound_of_continuousOn
    ((hH₀_sm.continuousOn_fderiv_of_isOpen sys.isOpen_Uc (by simp)).mono hK_dom_Uc)
  obtain ⟨cκ₁, cκ₂, hcκ₁, hcκ, hκ_bnd⟩ := FourierSobolev.W9KohnNirenberg.kappa_bounds_closure S
  obtain ⟨cf₁₁, cf₁₂, _, _, hfib1_bnd⟩ :=
    FourierSobolev.W9KohnNirenberg.fiberNormSq_bounds_closure S p (q + 1)
  obtain ⟨cf₂₁, cf₂₂, _, _, hfib2_bnd⟩ :=
    FourierSobolev.W9KohnNirenberg.fiberNormSq_bounds_closure S p (q - 1)
  obtain ⟨cf₀₁, cf₀₂, _, _, hfib0_bnd⟩ :=
    FourierSobolev.W9KohnNirenberg.fiberNormSq_bounds_closure S p q
  let F_fl : Cn n → FormIdx n p (q - 1) → FormIdx n p (q - 1) → ℂ := fun z a b =>
    ((S.kappa z : ℂ)⁻¹) *
      ((S.G z).transpose.submatrix a.1.toTuple b.1.toTuple).det *
      ((S.G z).submatrix a.2.toTuple b.2.toTuple).det
  have hF_fl_cont : ContinuousOn F_fl K_dom := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    have hκc : ContinuousOn (fun z => ((S.kappa z : ℂ)⁻¹)) K_dom :=
      ContinuousOn.inv₀
        (Complex.ofRealCLM.continuous.comp_continuousOn
          (S.continuousOn_kappa_closure.mono (hK_dom_Ω.trans subset_closure)))
        fun z hz => Complex.ofReal_ne_zero.mpr (S.kappa_pos (sys.Uc_sub_Nhd (hK_dom_Uc hz))).ne'
    have hGc : ∀ r c : Fin n, ContinuousOn (fun z => S.G z r c) K_dom := fun r c =>
      (S.smooth_G r c).continuousOn.mono (hK_dom_Uc.trans sys.Uc_sub_Nhd)
    have hd1 : ContinuousOn (fun z => ((S.G z).transpose.submatrix a.1.toTuple b.1.toTuple).det) K_dom := by
      have heq : (fun z => ((S.G z).transpose.submatrix a.1.toTuple b.1.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ r : Fin p, S.G z (b.1.toTuple r) (a.1.toTuple (σ r)) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact continuousOn_finsetSum Finset.univ fun σ _ =>
        continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun r _ => hGc _ _)
    have hd2 : ContinuousOn (fun z => ((S.G z).submatrix a.2.toTuple b.2.toTuple).det) K_dom := by
      have heq : (fun z => ((S.G z).submatrix a.2.toTuple b.2.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin (q - 1)),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) *
              ∏ r : Fin (q - 1), S.G z (a.2.toTuple (σ r)) (b.2.toTuple r) := by
        funext z
        rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact continuousOn_finsetSum Finset.univ fun σ _ =>
        continuousOn_const.mul (continuousOn_finsetProd Finset.univ fun r _ => hGc _ _)
    exact (hκc.mul hd1).mul hd2
  obtain ⟨M_fl, hM_fl⟩ := hK_dom_comp.exists_bound_of_continuousOn hF_fl_cont
  have hχ_nonneg : ∀ y : C87.ChartSpace n, ‖χProd y‖ ≤ 1 := by
    intro y
    change ‖(χ₁ y.1 : ℂ) * (χ₂ y.2 : ℂ)‖ ≤ 1
    rw [norm_mul, Complex.norm_of_nonneg (hχ₁_rng y.1).1, Complex.norm_of_nonneg (hχ₂_rng y.2).1]
    calc χ₁ y.1 * χ₂ y.2 ≤ 1 * 1 :=
        mul_le_mul (hχ₁_rng y.1).2 (hχ₂_rng y.2).2 (hχ₂_rng y.2).1 zero_le_one
      _ = 1 := one_mul 1
  have hvol_ball_pos :
      0 < (MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume 0 hr₁_pos).ne'
      (MeasureTheory.measure_ball_lt_top).ne
  have hvol_t_pos : 0 < (MeasureTheory.volume (Metric.ball t₀ (δ / 2))).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos MeasureTheory.volume t₀ (by positivity)).ne'
      (MeasureTheory.measure_ball_lt_top).ne
  obtain ⟨c_low, hc_low_pos, hc_low_eq⟩ : ∃ c_low : ℝ, 0 < c_low ∧ c_low =
      ((2 * Real.pi)⁻¹) ^ (2 * n - 1) *
        ((MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁)).toReal *
          (MeasureTheory.volume (Metric.ball t₀ (δ / 2))).toReal) *
        (‖c₀‖ / 2) ^ 2 * (1 / 2 : ℝ) ^ (2 * ε) :=
    ⟨_,
      mul_pos
        (mul_pos
          (mul_pos (pow_pos (inv_pos.mpr (mul_pos zero_lt_two Real.pi_pos)) _)
            (mul_pos hvol_ball_pos hvol_t_pos))
          (sq_pos_of_pos (div_pos hc₀_pos zero_lt_two)))
        (Real.rpow_pos_of_pos (by norm_num) _),
      rfl⟩
  -- Volume of `K_dom` under `S.dVg` is finite (`≤ cκ₂ * (volume K_dom).toReal`)
  have hdVg_K_lt_top : S.dVg (S.Ω ∩ K_dom) < ⊤ := by
    have h_le_K : S.dVg (S.Ω ∩ K_dom) ≤ S.dVg K_dom := MeasureTheory.measure_mono Set.inter_subset_right
    have h_le_vol : S.dVg K_dom ≤ ENNReal.ofReal cκ₂ * MeasureTheory.volume K_dom := by
      rw [C83.W9.Setting.dVg, MeasureTheory.withDensity_apply _ hK_dom_comp.measurableSet]
      calc ∫⁻ z in K_dom, ENNReal.ofReal (S.kappa z)
          ≤ ∫⁻ _ in K_dom, ENNReal.ofReal cκ₂ := by
              refine MeasureTheory.setLIntegral_mono' hK_dom_comp.measurableSet fun z hz => ?_
              exact ENNReal.ofReal_le_ofReal (hκ_bnd z (subset_closure (hK_dom_Ω hz))).2
        _ = ENNReal.ofReal cκ₂ * MeasureTheory.volume K_dom := by
              rw [MeasureTheory.setLIntegral_const, mul_comm]
    exact lt_of_le_of_lt (h_le_K.trans h_le_vol)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK_dom_comp.measure_lt_top)
  obtain ⟨volK, hvolK_nn, hvolK_eq⟩ : ∃ volK : ℝ, 0 ≤ volK ∧ volK = (S.dVg (S.Ω ∩ K_dom)).toReal :=
    ⟨_, ENNReal.toReal_nonneg, rfl⟩
  have hest_R : ∃ C_up : ℝ, 0 ≤ C_up ∧ ∀ R : ℝ, max 1 (2 * r₁) ≤ R →
      c_low * R ^ (2 * ε) ≤ C_up * (R + 1) ^ 2 := by
    obtain ⟨C_φ, hC_φ_nn, hC_φ_eq⟩ : ∃ C_φ : ℝ, 0 ≤ C_φ ∧ C_φ = (1 + max Cχ 0) * max CΨ 0 :=
      ⟨_, mul_nonneg (add_nonneg zero_le_one (le_max_right _ _)) (le_max_right _ _), rfl⟩
    obtain ⟨B_d1, hB_d1_nn, hB_d1_eq⟩ : ∃ B_d1 : ℝ, 0 ≤ B_d1 ∧ B_d1 = C_φ * max ME₀ 0 + max ME₁ 0 :=
      ⟨_, add_nonneg (mul_nonneg hC_φ_nn (le_max_right _ _)) (le_max_right _ _), rfl⟩
    obtain ⟨B_d, hB_d_nn, hB_d_eq⟩ :
        ∃ B_d : ℝ, 0 ≤ B_d ∧ B_d = (Fintype.card (FormIdx n p (q + 1)) : ℝ) * ((q + 1 : ℝ) * B_d1) ^ 2 :=
      ⟨_, mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), rfl⟩
    obtain ⟨B_v1, hB_v1_nn, hB_v1_eq⟩ : ∃ B_v1 : ℝ, 0 ≤ B_v1 ∧
        B_v1 = (Fintype.card (FormIdx n p (q - 1)) : ℝ) * max M_fl 0 *
          ((n : ℝ) * (C_φ * max MH₀ 0 + max MH₁ 0)) :=
      ⟨_, mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
        (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (mul_nonneg hC_φ_nn (le_max_right _ _)) (le_max_right _ _))), rfl⟩
    obtain ⟨B_v, hB_v_nn, hB_v_eq⟩ :
        ∃ B_v : ℝ, 0 ≤ B_v ∧ B_v = (Fintype.card (FormIdx n p (q - 1)) : ℝ) * B_v1 ^ 2 :=
      ⟨_, mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _), rfl⟩
    obtain ⟨M_en, hM_en_nn, hM_en_eq⟩ : ∃ M_en : ℝ, 0 ≤ M_en ∧
        M_en = (max cf₁₂ 0 * B_d + max cf₂₂ 0 * B_v + max cf₀₂ 0 * (max ME₀ 0) ^ 2) * volK :=
      ⟨_, mul_nonneg (add_nonneg (add_nonneg (mul_nonneg (le_max_right _ _) hB_d_nn)
        (mul_nonneg (le_max_right _ _) hB_v_nn)) (mul_nonneg (le_max_right _ _) (sq_nonneg _))) hvolK_nn, rfl⟩
    refine ⟨C * M_en, mul_nonneg hC.le hM_en_nn, fun R hR => ?_⟩
    have hR1 : 1 ≤ R := (le_max_left 1 (2 * r₁)).trans hR
    have hR2r : 2 * r₁ ≤ R := (le_max_right 1 (2 * r₁)).trans hR
    have hR_nn : 0 ≤ R := by linarith only [hR1]
    let ξ₀ : C87.TangentialSpace (2 * n - 1) := R • e₀
    have hξ₀_norm : ‖ξ₀‖ = R := by
      rw [norm_smul, Real.norm_of_nonneg hR_nn, he₀_norm, mul_one]
    let e_R : C87.ChartSpace n → ℂ := fun y => Complex.exp (Complex.I * (inner ℝ y.1 ξ₀ : ℂ))
    let u_R : C87.ChartSpace n → ℂ := fun y => e_R y * χProd y
    have he_R_sm : ContDiff ℝ ∞ e_R := by
      let f_in : C87.ChartSpace n →L[ℝ] ℝ :=
        (innerSL ℝ ξ₀).comp (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ)
      have hf : ∀ y : C87.ChartSpace n, inner ℝ y.1 ξ₀ = f_in y := fun y => by
        dsimp only [f_in, ContinuousLinearMap.comp_apply]
        have h1 : (ContinuousLinearMap.fst ℝ (C87.TangentialSpace (2 * n - 1)) ℝ) y = y.1 := by simp
        have h2 : (innerSL ℝ ξ₀) y.1 = inner ℝ ξ₀ y.1 := by simp
        rw [h1, h2, real_inner_comm]
      have heq : e_R = fun y => Complex.exp (Complex.I * (f_in y : ℂ)) :=
        funext fun y => by dsimp only [e_R]; rw [hf y]
      rw [heq]
      exact (Complex.ofRealCLM.contDiff.comp f_in.contDiff |>.const_smul Complex.I).cexp
    have hu_R_sm : ContDiff ℝ ∞ u_R := he_R_sm.mul hχProd_sm
    let φ_R : Cn n → ℂ := fun z => if z ∈ sys.Uc then u_R (sys.Ψ z) else 0
    have hφ_R_van : ∀ z ∉ K_dom, φ_R z = 0 := by
      intro z hz
      by_cases hzUc : z ∈ sys.Uc
      · have hnotK₀ : sys.Ψ z ∉ K₀ := fun h => hz ⟨sys.Ψ z, h, sys.left_inv z hzUc⟩
        have hχ0 : χProd (sys.Ψ z) = 0 := by
          rw [Set.mem_prod] at hnotK₀
          rcases not_and_or.mp hnotK₀ with h1 | h2
          · simp [χProd, image_eq_zero_of_notMem_tsupport h1]
          · simp [χProd, image_eq_zero_of_notMem_tsupport h2]
        simp [φ_R, hzUc, u_R, hχ0]
      · simp [φ_R, hzUc]
    have hφ_R_sm : ContDiff ℝ ∞ φ_R := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ sys.Uc
      · have hev : φ_R =ᶠ[𝓝 z] fun w => u_R (sys.Ψ w) :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Uc, sys.isOpen_Uc.mem_nhds hz,
            fun w hw => ite_eq_left hw⟩
        exact ((hu_R_sm.contDiffAt.comp z (sys.smooth_Ψ.contDiffAt (sys.isOpen_Uc.mem_nhds hz)))).congr_of_eventuallyEq hev
      · have hzK : z ∉ K_dom := fun h => hz (hK_dom_Uc h)
        have hev : φ_R =ᶠ[𝓝 z] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨K_domᶜ, hK_dom_comp.isClosed.isOpen_compl.mem_nhds hzK,
            fun w hw => hφ_R_van w hw⟩
        exact contDiffAt_const.congr_of_eventuallyEq hev
    let ϕ_R : PQForm n p q := fun z => φ_R z • E₀ z
    have hϕ_R_van : ∀ z ∉ K_dom, ϕ_R z = 0 := fun z hz => by simp [ϕ_R, hφ_R_van z hz]
    have hϕ_R_sm : ContDiff ℝ ∞ ϕ_R := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hz : z ∈ sys.Uc
      · exact (hφ_R_sm.contDiffAt.smul (hE₀_sm.contDiffAt (sys.isOpen_Uc.mem_nhds hz)))
      · have hzK : z ∉ K_dom := fun h => hz (hK_dom_Uc h)
        have hev : ϕ_R =ᶠ[𝓝 z] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨K_domᶜ, hK_dom_comp.isClosed.isOpen_compl.mem_nhds hzK,
            fun w hw => hϕ_R_van w hw⟩
        exact contDiffAt_const.congr_of_eventuallyEq hev
    have hϕ_R_supp : C83.W9.VanishesOutsideCompactInClosure S.Ω U ϕ_R := by
      refine ⟨K_dom, hK_dom_comp, fun z hz => ⟨(hK_dom_sub hz).1, subset_closure (hK_dom_sub hz).2⟩,
        fun z _ hznot => hϕ_R_van z hznot⟩
    have hϕ_R_norm : ∀ z ∈ frontier S.Ω ∩ U, C83.W9.VanishesNormalAt S z (ϕ_R z) := by
      intro z hz
      have hznot : z ∉ K_dom := fun h => by
        have hzin : z ∈ interior S.Ω := by rw [S.isOpen_Ω.interior_eq]; exact hK_dom_Ω h
        exact hz.1.2 hzin
      rw [hϕ_R_van z hznot]
      exact C83.W9.vanishesNormalAt_zero S z
    have hϕ_mem : ϕ_R ∈ C83.W9.DpqW9 S U p q :=
      ⟨hq1, hqn, smoothOnClosureW9_of_contDiff hϕ_R_sm, hϕ_R_supp, hϕ_R_norm⟩
    have hsub_ϕ := hest ϕ_R hϕ_mem
    -- Lower bound on `tangentialNormSq sys ε ϕ_R`
    let g_x : C87.TangentialSpace (2 * n - 1) → ℂ :=
      fun x' => Complex.exp (Complex.I * (inner ℝ x' ξ₀ : ℂ)) * (χ₁ x' : ℂ)
    have hg_x_sm : ContDiff ℝ ∞ g_x := by
      have hf : ∀ x' : C87.TangentialSpace (2 * n - 1), inner ℝ x' ξ₀ = (innerSL ℝ ξ₀) x' := fun x' => by
        have h2 : (innerSL ℝ ξ₀) x' = inner ℝ ξ₀ x' := by simp
        rw [h2, real_inner_comm]
      have heq : g_x = fun x' => Complex.exp (Complex.I * ((innerSL ℝ ξ₀ x' : ℝ) : ℂ)) * (χ₁ x' : ℂ) :=
        funext fun x' => by dsimp only [g_x]; rw [hf x']
      rw [heq]
      exact ((Complex.ofRealCLM.contDiff.comp (innerSL ℝ ξ₀).contDiff |>.const_smul Complex.I).cexp).mul
        hχ₁c_sm
    have hg_x_cs : HasCompactSupport g_x :=
      hχ₁c_cs.mul_left
    have htilde_eq : ∀ t ∈ Metric.ball t₀ (δ / 2),
        (fun x' => C83.W9.tildeCoeff sys ϕ_R I₀ J₀ (x', t)) = g_x := by
      intro t ht
      funext x'
      have ht_ball : t ∈ Metric.ball t₀ δ := Metric.ball_subset_ball (by linarith only [hδ_pos]) ht
      have hχ₂_one : χ₂ t = 1 := hV₂_eq t (hV₂_sub (Metric.ball_subset_closedBall ht))
      have ht_neg : t < 0 := by
        have hd_t : |t - t₀| < δ / 2 := by simpa [Real.dist_eq] using ht
        linarith only [(abs_lt.mp hd_t).2, hδ_le_t₀, hδ_pos, ht₀_neg]
      by_cases hx' : x' ∈ Metric.ball x'₀ δ
      · have hy_mem : (x', t) ∈ sys.Ψ '' (U ∩ S.Ω) := hbox_sub ⟨hx', ht_ball⟩
        have hy_Uc : (x', t) ∈ sys.Ψ '' sys.Uc :=
          Set.image_mono (Set.inter_subset_left.trans hU_Uc) hy_mem
        have hzUc : sys.Ψinv (x', t) ∈ sys.Uc := sys.mapsTo_Ψinv hy_Uc
        have hΨ_inv : sys.Ψ (sys.Ψinv (x', t)) = (x', t) := sys.right_inv hy_Uc
        simp only [C83.W9.tildeCoeff, hy_Uc, ht_neg.le, and_self, ↓reduceIte]
        change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv (x', t)))
            (φ_R (sys.Ψinv (x', t)) • E₀ (sys.Ψinv (x', t)))) I₀ J₀ = g_x x'
        rw [C87.frameCoeff_smul, FormFiber.coeff_smul]
        have hEc : FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv (x', t)))
            (E₀ (sys.Ψinv (x', t)))) I₀ J₀ = 1 := by
          simpa [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff] using
            hE₀_coeff (sys.Ψinv (x', t)) hzUc I₀ J₀
        rw [hEc, mul_one]
        simp only [φ_R, hzUc, ↓reduceIte, hΨ_inv, u_R, e_R, χProd, hχ₂_one, Complex.ofReal_one,
          mul_one, g_x]
      · have hnot_supp : x' ∉ tsupport χ₁ := fun h => hx' (hχ₁_supp h)
        have hχ₁0 : χ₁ x' = 0 := image_eq_zero_of_notMem_tsupport hnot_supp
        simp only [g_x, hχ₁0, Complex.ofReal_zero, mul_zero]
        by_cases hy : (x', t) ∈ sys.Ψ '' sys.Uc ∧ t ≤ 0
        · simp only [C83.W9.tildeCoeff, hy, and_self, ↓reduceIte]
          have hzUc : sys.Ψinv (x', t) ∈ sys.Uc := sys.mapsTo_Ψinv hy.1
          have hΨ_inv : sys.Ψ (sys.Ψinv (x', t)) = (x', t) := sys.right_inv hy.1
          have hφ0 : φ_R (sys.Ψinv (x', t)) = 0 := by
            simp [φ_R, hzUc, hΨ_inv, u_R, χProd, hχ₁0]
          change FormFiber.coeff (C87.frameCoeff (fun a => sys.L a (sys.Ψinv (x', t)))
              (φ_R (sys.Ψinv (x', t)) • E₀ (sys.Ψinv (x', t)))) I₀ J₀ = 0
          rw [hφ0, zero_smul, C87.frameCoeff_zero, FormFiber.coeff_zero]
        · simp only [C83.W9.tildeCoeff]
          exact ite_eq_right hy
    have hslice_low : ENNReal.ofReal
        (((2 * Real.pi)⁻¹) ^ (2 * n - 1) *
          (MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁)).toReal *
          ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2)) ≤
        C83.W9.sliceTangentialNormSq ε g_x := by
      rw [sliceTangentialNormSq_eq_fourierHat ε hg_x_sm hg_x_cs]
      have hfun : (fun ξ' => ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε * ‖FourierSobolev.fourierHat g_x ξ'‖ ^ 2)) =
          fun ξ' => ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
            ‖FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) (ξ' - ξ₀)‖ ^ 2) := by
        funext ξ'
        rw [fourierHat_modulate ξ₀ (fun x' => (χ₁ x' : ℂ)) ξ']
      rw [hfun]
      have hset_le := MeasureTheory.setLIntegral_le_lintegral (Metric.ball ξ₀ r₁)
        (fun ξ' => ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
          ‖FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) (ξ' - ξ₀)‖ ^ 2))
        (μ := C83.W9.dbarMeasure (2 * n - 1))
      refine le_trans ?_ hset_le
      have hpt : ∀ ξ' ∈ Metric.ball ξ₀ r₁,
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2) ≤
            ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
              ‖FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) (ξ' - ξ₀)‖ ^ 2) := by
        intro ξ' hξ'
        apply ENNReal.ofReal_le_ofReal
        have hdiff_lt : ‖ξ' - ξ₀‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hξ'
        have hhat := hhat_low (ξ' - ξ₀) (by simpa [Metric.mem_ball, dist_eq_norm] using hdiff_lt)
        have hξ_ge : R / 2 ≤ ‖ξ'‖ := by
          have hrev := norm_sub_norm_le ξ₀ (ξ₀ - ξ')
          rw [sub_sub_cancel, hξ₀_norm] at hrev
          have h1' : ‖ξ₀ - ξ'‖ < r₁ := by simpa [norm_sub_rev] using hdiff_lt
          linarith only [hrev, h1', hR2r]
        have h1ξ : (R / 2) ^ 2 ≤ 1 + ‖ξ'‖ ^ 2 := by
          have hsq : (R / 2) ^ 2 ≤ ‖ξ'‖ ^ 2 :=
            pow_le_pow_left₀ (div_nonneg hR_nn zero_le_two) hξ_ge 2
          linarith only [hsq]
        have hrpow : (1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) ≤ (1 + ‖ξ'‖ ^ 2) ^ ε := by
          calc (1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε)
              = (R / 2) ^ (2 * ε) := by
                  rw [← Real.mul_rpow (by positivity) hR_nn, show (1 / 2 : ℝ) * R = R / 2 by ring]
            _ = ((R / 2) ^ 2) ^ ε := by
                  rw [← Real.rpow_natCast (R / 2) 2, ← Real.rpow_mul (div_nonneg hR_nn zero_le_two)]
                  push_cast; rfl
            _ ≤ (1 + ‖ξ'‖ ^ 2) ^ ε := Real.rpow_le_rpow (sq_nonneg _) h1ξ hε.le
        have hsq_hat : (‖c₀‖ / 2) ^ 2 ≤ ‖FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) (ξ' - ξ₀)‖ ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (norm_nonneg _) zero_le_two) hhat 2
        exact mul_le_mul hrpow hsq_hat (sq_nonneg _)
          (Real.rpow_nonneg (add_nonneg zero_le_one (sq_nonneg _)) _)
      calc ENNReal.ofReal
            (((2 * Real.pi)⁻¹) ^ (2 * n - 1) *
              (MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁)).toReal *
              ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2))
          = ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2) *
              (ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ (2 * n - 1)) *
                MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁)) := by
              conv_rhs =>
                rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)
                  (x := (0 : C87.TangentialSpace (2 * n - 1))) (r := r₁)).ne]
                rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; ring
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2) *
              (C83.W9.dbarMeasure (2 * n - 1)) (Metric.ball ξ₀ r₁) := by
              have hvol_eq : MeasureTheory.volume (Metric.ball ξ₀ r₁) =
                  MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁) := by
                have hmp := MeasureTheory.measurePreserving_add_right
                  (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))) ξ₀
                have hpre : (fun ξ => ξ + ξ₀) ⁻¹' Metric.ball ξ₀ r₁ =
                    Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁ := by
                  ext ξ; simp [Metric.mem_ball, dist_eq_norm]
                rw [← hpre, hmp.measure_preimage measurableSet_ball.nullMeasurableSet]
              rw [C83.W9.dbarMeasure, MeasureTheory.Measure.smul_apply, smul_eq_mul, hvol_eq]
        _ = ∫⁻ _ in Metric.ball ξ₀ r₁,
              ENNReal.ofReal ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2)
                ∂(C83.W9.dbarMeasure (2 * n - 1)) := by
              rw [MeasureTheory.setLIntegral_const]
        _ ≤ ∫⁻ ξ' in Metric.ball ξ₀ r₁,
              ENNReal.ofReal ((1 + ‖ξ'‖ ^ 2) ^ ε *
                ‖FourierSobolev.fourierHat (fun x' => (χ₁ x' : ℂ)) (ξ' - ξ₀)‖ ^ 2)
                ∂(C83.W9.dbarMeasure (2 * n - 1)) :=
              MeasureTheory.setLIntegral_mono' measurableSet_ball hpt
    have htan_low : ENNReal.ofReal (c_low * R ^ (2 * ε)) ≤ C83.W9.tangentialNormSq sys ε ϕ_R := by
      have hterm : C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys ϕ_R I₀ J₀) ≤
          C83.W9.tangentialNormSq sys ε ϕ_R := by
        unfold C83.W9.tangentialNormSq
        calc C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys ϕ_R I₀ J₀)
            ≤ ∑ J : MultiIdx n q, C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys ϕ_R I₀ J) :=
              Finset.single_le_sum
                (f := fun J => C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys ϕ_R I₀ J))
                (fun _ _ => zero_le) (Finset.mem_univ J₀)
          _ ≤ ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
                C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys ϕ_R I J) :=
              Finset.single_le_sum
                (f := fun I => ∑ J : MultiIdx n q,
                  C83.W9.scalarTangentialNormSq ε (C83.W9.tildeCoeff sys ϕ_R I J))
                (fun _ _ => zero_le) (Finset.mem_univ I₀)
      refine le_trans ?_ hterm
      unfold C83.W9.scalarTangentialNormSq
      have hsub_Iic : Metric.ball t₀ (δ / 2) ⊆ Set.Iic (0 : ℝ) := by
        intro t ht
        have hd_t : |t - t₀| < δ / 2 := by simpa [Real.dist_eq] using ht
        change t ≤ 0
        linarith only [(abs_lt.mp hd_t).2, hδ_le_t₀, hδ_pos, ht₀_neg]
      refine le_trans ?_ (MeasureTheory.lintegral_mono_set hsub_Iic)
      have ht_const : ∀ t ∈ Metric.ball t₀ (δ / 2),
          ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ (2 * n - 1) *
            (MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁)).toReal *
            ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2)) ≤
            C83.W9.sliceTangentialNormSq ε (fun x' => C83.W9.tildeCoeff sys ϕ_R I₀ J₀ (x', t)) := by
        intro t ht
        rw [htilde_eq t ht]
        exact hslice_low
      calc ENNReal.ofReal (c_low * R ^ (2 * ε))
          = ENNReal.ofReal
              (((2 * Real.pi)⁻¹) ^ (2 * n - 1) *
                (MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁)).toReal *
                ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2)) *
              MeasureTheory.volume (Metric.ball t₀ (δ / 2)) := by
              conv_rhs =>
                rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ball_lt_top (μ := MeasureTheory.volume)
                  (x := t₀) (r := δ / 2)).ne, ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg
                    (pow_nonneg (inv_nonneg.mpr (mul_nonneg zero_le_two Real.pi_pos.le)) _)
                    ENNReal.toReal_nonneg) (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                      (Real.rpow_nonneg hR_nn _)) (sq_nonneg _)))]
              congr 1; rw [hc_low_eq]; ring
        _ = ∫⁻ _ in Metric.ball t₀ (δ / 2),
              ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ (2 * n - 1) *
                (MeasureTheory.volume (Metric.ball (0 : C87.TangentialSpace (2 * n - 1)) r₁)).toReal *
                ((1 / 2 : ℝ) ^ (2 * ε) * R ^ (2 * ε) * (‖c₀‖ / 2) ^ 2)) := by
              rw [MeasureTheory.setLIntegral_const]
        _ ≤ ∫⁻ t in Metric.ball t₀ (δ / 2),
              C83.W9.sliceTangentialNormSq ε (fun x' => C83.W9.tildeCoeff sys ϕ_R I₀ J₀ (x', t)) :=
              MeasureTheory.setLIntegral_mono' measurableSet_ball ht_const
    -- Energy upper bound for `ϕ_R`
    have hφ_norm : ∀ w, ‖φ_R w‖ ≤ 1 := by
      intro w
      by_cases hw : w ∈ sys.Uc
      · simp only [φ_R, hw, ↓reduceIte, u_R, e_R]
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        exact hχ_nonneg (sys.Ψ w)
      · simp [φ_R, hw]
    have hφ_deriv : ∀ z ∈ K_dom, ‖fderiv ℝ φ_R z‖ ≤ C_φ * (R + 1) := by
      intro z hz
      have hzUc : z ∈ sys.Uc := hK_dom_Uc hz
      have hΨz_K₀ : sys.Ψ z ∈ K₀ := by
        rcases hz with ⟨y, hyK₀, rfl⟩
        rw [sys.right_inv (hK_dom_Uc.trans (Set.Subset.rfl) |> fun _ => hK₀_Uc hyK₀)]
        exact hyK₀
      have hev : φ_R =ᶠ[𝓝 z] fun w => u_R (sys.Ψ w) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Uc, sys.isOpen_Uc.mem_nhds hzUc,
          fun w hw => ite_eq_left hw⟩
      have hdiff_Ψ : DifferentiableAt ℝ sys.Ψ z :=
        (sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds hzUc)
      have hdiff_e : DifferentiableAt ℝ e_R (sys.Ψ z) := (fderiv_cexp_inner ξ₀ (sys.Ψ z)).differentiableAt
      have hdiff_χ : DifferentiableAt ℝ χProd (sys.Ψ z) := (hχProd_sm.differentiable (by simp)) _
      have hfderiv_u : fderiv ℝ u_R (sys.Ψ z) =
          e_R (sys.Ψ z) • fderiv ℝ χProd (sys.Ψ z) + χProd (sys.Ψ z) • fderiv ℝ e_R (sys.Ψ z) :=
        fderiv_fun_mul hdiff_e hdiff_χ
      have h_e_norm : ‖fderiv ℝ e_R (sys.Ψ z)‖ ≤ R := by
        calc ‖fderiv ℝ e_R (sys.Ψ z)‖ ≤ ‖ξ₀‖ := norm_fderiv_cexp_inner_le ξ₀ (sys.Ψ z)
          _ = R := hξ₀_norm
      have h_χ_norm : ‖fderiv ℝ χProd (sys.Ψ z)‖ ≤ max Cχ 0 :=
        (hCχ (sys.Ψ z) hΨz_K₀).trans (le_max_left _ _)
      have h_u_le : ‖fderiv ℝ u_R (sys.Ψ z)‖ ≤ (1 + max Cχ 0) * (R + 1) := by
        have h1 := norm_add_le (e_R (sys.Ψ z) • fderiv ℝ χProd (sys.Ψ z))
          (χProd (sys.Ψ z) • fderiv ℝ e_R (sys.Ψ z))
        have he_norm : ‖e_R (sys.Ψ z)‖ = 1 := by
          dsimp only [e_R]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
        rw [norm_smul, norm_smul, he_norm, one_mul] at h1
        have h2 := mul_le_mul (hχ_nonneg (sys.Ψ z)) h_e_norm (norm_nonneg _) zero_le_one
        rw [one_mul] at h2
        rw [hfderiv_u]
        calc ‖e_R (sys.Ψ z) • fderiv ℝ χProd (sys.Ψ z) + χProd (sys.Ψ z) • fderiv ℝ e_R (sys.Ψ z)‖
            ≤ max Cχ 0 + R := by linarith only [h1, h_χ_norm, h2]
          _ ≤ (1 + max Cχ 0) * (R + 1) := by nlinarith only [le_max_right Cχ 0, hR_nn]
      have hcomp := fderiv_comp z ((hu_R_sm.differentiable (by simp)) (sys.Ψ z)) hdiff_Ψ
      rw [hev.fderiv_eq, show (fun w => u_R (sys.Ψ w)) = u_R ∘ sys.Ψ from rfl, hcomp]
      have hΨ_norm : ‖fderiv ℝ sys.Ψ z‖ ≤ max CΨ 0 := (hCΨ z hz).trans (le_max_left _ _)
      calc ‖(fderiv ℝ u_R (sys.Ψ z)).comp (fderiv ℝ sys.Ψ z)‖
          ≤ ‖fderiv ℝ u_R (sys.Ψ z)‖ * ‖fderiv ℝ sys.Ψ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ((1 + max Cχ 0) * (R + 1)) * max CΨ 0 :=
            mul_le_mul h_u_le hΨ_norm (norm_nonneg _)
              (mul_nonneg (add_nonneg zero_le_one (le_max_right _ _)) (add_nonneg hR_nn zero_le_one))
        _ = C_φ * (R + 1) := by rw [hC_φ_eq]; ring
    -- Pointwise bounds on `S.Ω` and `K_dom`
    have hdb_zero : ∀ z ∈ S.Ω \ K_dom, S.dbar ϕ_R z = 0 := by
      intro z ⟨hzΩ, hzK⟩
      have hopen_s : IsOpen (S.Ω \ K_dom) := S.isOpen_Ω.sdiff hK_dom_comp.isClosed
      apply FormFiber.ext
      intro I J
      simp only [C83.W9.Setting.dbar, FormFiber.coeff_zero]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_)
      have hconst0 : Set.EqOn (PQForm.coeff ϕ_R I (MultiIdx.erase J k.1 k.2)) (fun _ => 0) (S.Ω \ K_dom) :=
        fun w hw => by simp [PQForm.coeff, hϕ_R_van w hw.2]
      rw [C83.W9.dzbarLim_eq_of_contDiffOn S.isOpen_Ω hopen_s
        (contDiffOn_const.congr hconst0) k.1 ⟨hzΩ, hzK⟩]
      have hloc0 : PQForm.coeff ϕ_R I (MultiIdx.erase J k.1 k.2) =ᶠ[𝓝 z] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨S.Ω \ K_dom, hopen_s.mem_nhds ⟨hzΩ, hzK⟩, hconst0⟩
      simp [dzbar, dzbarDir, hloc0.fderiv_eq]
    have hv_zero : ∀ z ∈ S.Ω \ K_dom, S.vartheta ϕ_R z = 0 := by
      intro z ⟨hzΩ, hzK⟩
      have hopen_s : IsOpen (S.Ω \ K_dom) := S.isOpen_Ω.sdiff hK_dom_comp.isClosed
      let tH : PQForm n p q := fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (ϕ_R w)
      have htH0 : ∀ w ∉ K_dom, tH w = 0 := fun w hw => by
        simp [tH, hϕ_R_van w hw, C83.W9.metricSharp_zero]
      change ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z)
        (FormFiber.ofCoeff fun I K => -koszulSign p * ∑ k : Fin n,
          C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z) = 0
      have hinner0 : (FormFiber.ofCoeff fun I K => -koszulSign p * ∑ k : Fin n,
          C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K) z : FormFiber n p (q - 1)) = 0 := by
        apply FormFiber.ext
        intro I K
        simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
        have hconst0 : Set.EqOn (PQForm.prependBar tH I k K) (fun _ => 0) (S.Ω \ K_dom) := by
          intro w hw
          cases q with
          | zero => rw [prependBar_zero_deg]
          | succ r =>
            rw [prependBar_succ_eq]
            by_cases hk : k ∈ K.1
            · simp [hk]
            · simp [hk, PQForm.coeff, htH0 w hw.2]
        rw [C83.W9.dzLim_eq_of_contDiffOn S.isOpen_Ω hopen_s
          (contDiffOn_const.congr hconst0) k ⟨hzΩ, hzK⟩]
        have hloc0 : PQForm.prependBar tH I k K =ᶠ[𝓝 z] 0 :=
          Filter.eventuallyEq_iff_exists_mem.mpr ⟨S.Ω \ K_dom, hopen_s.mem_nhds ⟨hzΩ, hzK⟩, hconst0⟩
        simp [dz, dzDir, hloc0.fderiv_eq]
      rw [hinner0, C83.W9.metricFlat_zero, smul_zero]
    -- Bounds on `K_dom`
    have hnorm_ϕ_K : ∀ z ∈ K_dom, S.fiberNormSq z (ϕ_R z) ≤ max cf₀₂ 0 * (max ME₀ 0) ^ 2 := by
      intro z hz
      have h1 := (hfib0_bnd z (subset_closure (hK_dom_Ω hz)) (ϕ_R z)).2
      have hnorm : ‖ϕ_R z‖ ≤ max ME₀ 0 := by
        rw [norm_smul]
        calc ‖φ_R z‖ * ‖E₀ z‖ ≤ 1 * max ME₀ 0 :=
            mul_le_mul (hφ_norm z) ((hME₀ z hz).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
          _ = max ME₀ 0 := one_mul _
      calc S.fiberNormSq z (ϕ_R z) ≤ cf₀₂ * ‖ϕ_R z‖ ^ 2 := h1
        _ ≤ max cf₀₂ 0 * (max ME₀ 0) ^ 2 :=
            mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (sq_nonneg _) (by positivity)
    have hnorm_db_K : ∀ z ∈ K_dom, S.fiberNormSq z (S.dbar ϕ_R z) ≤ max cf₁₂ 0 * B_d * (R + 1) ^ 2 := by
      intro z hz
      have h1 := (hfib1_bnd z (subset_closure (hK_dom_Ω hz)) (S.dbar ϕ_R z)).2
      have hzUc : z ∈ sys.Uc := hK_dom_Uc hz
      have hzΩ : z ∈ S.Ω := hK_dom_Ω hz
      have hdiff_φ : DifferentiableAt ℝ φ_R z := (hφ_R_sm.differentiable (by simp)) _
      have hdiff_E₀ : DifferentiableAt ℝ E₀ z :=
        (hE₀_sm.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds hzUc)
      have hcoeff_le : ∀ (I : MultiIdx n p) (J : MultiIdx n (q + 1)),
          ‖FormFiber.coeff (S.dbar ϕ_R z) I J‖ ≤ (q + 1 : ℝ) * B_d1 * (R + 1) := by
        intro I J
        rw [S.dbar_eq_dbarCoord_of_mem_open ϕ_R hzΩ]
        change ‖koszulSign p * ∑ k ∈ J.1.attach,
            wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff ϕ_R I (MultiIdx.erase J k.1 k.2)) z‖ ≤
          (q + 1 : ℝ) * B_d1 * (R + 1)
        rw [norm_mul, norm_koszulSign, one_mul]
        have hterm : ∀ k ∈ J.1.attach,
            ‖wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff ϕ_R I (MultiIdx.erase J k.1 k.2)) z‖ ≤
              B_d1 * (R + 1) := by
          intro k _
          rw [norm_mul, norm_wedgeSign, one_mul]
          let K := MultiIdx.erase J k.1 k.2
          let projCLM : FormFiber n p q →L[ℝ] ℂ :=
            { toFun := fun f => f (I, K)
              map_add' := fun f g => rfl
              map_smul' := fun c f => rfl
              cont := PiLp.continuous_apply 2 _ (I, K) }
          have hproj_norm : ‖projCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one
            fun f => by rw [one_mul]; exact PiLp.norm_apply_le f (I, K)
          have hE_eq : PQForm.coeff E₀ I K = projCLM ∘ E₀ := rfl
          have hdiff_EK : DifferentiableAt ℝ (PQForm.coeff E₀ I K) z :=
            hE_eq ▸ projCLM.differentiableAt.comp z hdiff_E₀
          have heq_c : PQForm.coeff ϕ_R I K = fun w => φ_R w * PQForm.coeff E₀ I K w := by
            funext w
            simp [PQForm.coeff, ϕ_R]
          have hfderiv_c : fderiv ℝ (PQForm.coeff ϕ_R I K) z =
              φ_R z • fderiv ℝ (PQForm.coeff E₀ I K) z +
                PQForm.coeff E₀ I K z • fderiv ℝ φ_R z := by
            rw [heq_c]
            exact fderiv_fun_mul hdiff_φ hdiff_EK
          have hE_norm : ‖PQForm.coeff E₀ I K z‖ ≤ max ME₀ 0 :=
            ((PiLp.norm_apply_le (E₀ z) (I, K)).trans (hME₀ z hz)).trans (le_max_left _ _)
          have hfE_norm : ‖fderiv ℝ (PQForm.coeff E₀ I K) z‖ ≤ max ME₁ 0 := by
            rw [hE_eq, fderiv_comp z projCLM.differentiableAt hdiff_E₀, projCLM.fderiv]
            calc ‖projCLM.comp (fderiv ℝ E₀ z)‖
                ≤ ‖projCLM‖ * ‖fderiv ℝ E₀ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ 1 * max ME₁ 0 :=
                  mul_le_mul hproj_norm ((hME₁ z hz).trans (le_max_left _ _)) (norm_nonneg _) zero_le_one
              _ = max ME₁ 0 := one_mul _
          have hfd_le : ‖fderiv ℝ (PQForm.coeff ϕ_R I K) z‖ ≤ B_d1 * (R + 1) := by
            rw [hfderiv_c]
            have hna := norm_add_le (φ_R z • fderiv ℝ (PQForm.coeff E₀ I K) z)
              (PQForm.coeff E₀ I K z • fderiv ℝ φ_R z)
            rw [norm_smul, norm_smul] at hna
            have h1' : ‖φ_R z‖ * ‖fderiv ℝ (PQForm.coeff E₀ I K) z‖ ≤ max ME₁ 0 * (R + 1) := by
              have hle1 : ‖φ_R z‖ * ‖fderiv ℝ (PQForm.coeff E₀ I K) z‖ ≤ max ME₁ 0 := by
                calc ‖φ_R z‖ * ‖fderiv ℝ (PQForm.coeff E₀ I K) z‖
                    ≤ 1 * max ME₁ 0 := mul_le_mul (hφ_norm z) hfE_norm (norm_nonneg _) zero_le_one
                  _ = max ME₁ 0 := one_mul _
              exact hle1.trans (le_mul_of_one_le_right (le_max_right ME₁ 0) (le_add_of_nonneg_left hR_nn))
            have h2' : ‖PQForm.coeff E₀ I K z‖ * ‖fderiv ℝ φ_R z‖ ≤ (C_φ * max ME₀ 0) * (R + 1) := by
              calc ‖PQForm.coeff E₀ I K z‖ * ‖fderiv ℝ φ_R z‖
                  ≤ max ME₀ 0 * (C_φ * (R + 1)) :=
                      mul_le_mul hE_norm (hφ_deriv z hz) (norm_nonneg _) (le_max_right ME₀ 0)
                _ = (C_φ * max ME₀ 0) * (R + 1) := by ring
            calc ‖φ_R z • fderiv ℝ (PQForm.coeff E₀ I K) z + PQForm.coeff E₀ I K z • fderiv ℝ φ_R z‖
                ≤ max ME₁ 0 * (R + 1) + (C_φ * max ME₀ 0) * (R + 1) := by linarith only [hna, h1', h2']
              _ = B_d1 * (R + 1) := by rw [hB_d1_eq]; ring
          exact (norm_dzbar_le _ _ z).trans hfd_le
        calc ‖∑ k ∈ J.1.attach,
              wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff ϕ_R I (MultiIdx.erase J k.1 k.2)) z‖
            ≤ ∑ k ∈ J.1.attach,
                ‖wedgeSign J.1 k.1 * dzbar k.1 (PQForm.coeff ϕ_R I (MultiIdx.erase J k.1 k.2)) z‖ :=
              norm_sum_le _ _
          _ ≤ ∑ _k ∈ J.1.attach, B_d1 * (R + 1) := Finset.sum_le_sum fun k hk => hterm k hk
          _ = (q + 1 : ℝ) * B_d1 * (R + 1) := by
              rw [Finset.sum_const, Finset.card_attach, J.2, nsmul_eq_mul]
              push_cast; ring
      have hsq_le : ‖S.dbar ϕ_R z‖ ^ 2 ≤ B_d * (R + 1) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ ij : FormIdx n p (q + 1), ‖S.dbar ϕ_R z ij‖ ^ 2
            ≤ ∑ _ij : FormIdx n p (q + 1), ((q + 1 : ℝ) * B_d1 * (R + 1)) ^ 2 := by
                refine Finset.sum_le_sum fun ij _ => ?_
                exact pow_le_pow_left₀ (norm_nonneg _) (hcoeff_le ij.1 ij.2) 2
          _ = B_d * (R + 1) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB_d_eq]; ring
      calc S.fiberNormSq z (S.dbar ϕ_R z) ≤ cf₁₂ * ‖S.dbar ϕ_R z‖ ^ 2 := h1
        _ ≤ max cf₁₂ 0 * B_d * (R + 1) ^ 2 := by
            rw [mul_assoc]
            exact mul_le_mul (le_max_left _ _) hsq_le (sq_nonneg _) (le_max_right _ _)
    have hnorm_v_K : ∀ z ∈ K_dom, S.fiberNormSq z (S.vartheta ϕ_R z) ≤ max cf₂₂ 0 * B_v * (R + 1) ^ 2 := by
      intro z hz
      have h1 := (hfib2_bnd z (subset_closure (hK_dom_Ω hz)) (S.vartheta ϕ_R z)).2
      have htH : ∀ w ∈ sys.Uc, (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (ϕ_R w) = φ_R w • H₀ w := by
        intro w hw
        dsimp only [ϕ_R]
        rw [metricSharp_smul, smul_comm (S.kappa w : ℂ)]
        dsimp only [H₀]
        rw [ite_eq_left hw]
      have hv_coeff_le : ∀ b : FormIdx n p (q - 1),
          ‖FormFiber.coeff (S.vartheta ϕ_R z) b.1 b.2‖ ≤ B_v1 * (R + 1) :=
        vartheta_coeff_bound S sys.isOpen_Uc ϕ_R φ_R H₀ hH₀_sm hφ_R_sm htH (hK_dom_Uc hz)
          C_φ (max MH₀ 0) (max MH₁ 0) (max M_fl 0) (R + 1) B_v1
          (hφ_norm z) (hφ_deriv z hz)
          ((hMH₀ z hz).trans (le_max_left _ _)) ((hMH₁ z hz).trans (le_max_left _ _))
          (fun a b => ((norm_le_pi_norm (F_fl z a) b).trans (norm_le_pi_norm (F_fl z) a)).trans
            ((hM_fl z hz).trans (le_max_left _ _)))
          hB_v1_eq hC_φ_nn (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
          (le_add_of_nonneg_left hR_nn)
      have hsq_le : ‖S.vartheta ϕ_R z‖ ^ 2 ≤ B_v * (R + 1) ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        calc ∑ b : FormIdx n p (q - 1), ‖S.vartheta ϕ_R z b‖ ^ 2
            ≤ ∑ _b : FormIdx n p (q - 1), (B_v1 * (R + 1)) ^ 2 :=
              Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (hv_coeff_le b) 2
          _ = B_v * (R + 1) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hB_v_eq]; ring
      calc S.fiberNormSq z (S.vartheta ϕ_R z) ≤ cf₂₂ * ‖S.vartheta ϕ_R z‖ ^ 2 := h1
        _ ≤ max cf₂₂ 0 * B_v * (R + 1) ^ 2 := by
            rw [mul_assoc]
            exact mul_le_mul (le_max_left _ _) hsq_le (sq_nonneg _) (le_max_right _ _)
    have hcont_ϕ : ContinuousOn ϕ_R K_dom := hϕ_R_sm.continuous.continuousOn
    have hcont_db : ContinuousOn (S.dbar ϕ_R) K_dom := by
      have hcd : ContDiffOn ℝ ∞ (C87.dbarCoord ϕ_R) Set.univ :=
        C87.contDiffOn_dbarCoord_top isOpen_univ hϕ_R_sm.contDiffOn
      exact (hcd.continuousOn.mono (Set.subset_univ _)).congr
        fun z hz => S.dbar_eq_dbarCoord_of_mem_open ϕ_R (hK_dom_Ω hz)
    have hcont_v : ContinuousOn (S.vartheta ϕ_R) K_dom := by
      refine vartheta_continuousOn_of_eq S sys.isOpen_Uc sys.Uc_sub_Nhd hK_dom_Uc hK_dom_Ω
        ϕ_R φ_R H₀ hφ_R_sm hH₀_sm fun w hw => ?_
      dsimp only [ϕ_R]
      rw [metricSharp_smul, smul_comm (S.kappa w : ℂ)]
      dsimp only [H₀]
      rw [ite_eq_left hw]
    have hL2_ϕ := l2NormSq_compact_bound S hK_dom_comp hK_dom_Ω hdVg_K_lt_top ϕ_R
      (max cf₀₂ 0 * (max ME₀ 0) ^ 2) hcont_ϕ (fun z hz => hϕ_R_van z hz.2) hnorm_ϕ_K
    have hL2_db := l2NormSq_compact_bound S hK_dom_comp hK_dom_Ω hdVg_K_lt_top (S.dbar ϕ_R)
      (max cf₁₂ 0 * B_d * (R + 1) ^ 2) hcont_db hdb_zero hnorm_db_K
    have hL2_v := l2NormSq_compact_bound S hK_dom_comp hK_dom_Ω hdVg_K_lt_top (S.vartheta ϕ_R)
      (max cf₂₂ 0 * B_v * (R + 1) ^ 2) hcont_v hv_zero hnorm_v_K
    rw [← hvolK_eq] at hL2_ϕ hL2_db hL2_v
    have hL2_ϕ' : S.l2NormSq ϕ_R ≤ max cf₀₂ 0 * (max ME₀ 0) ^ 2 * volK * (R + 1) ^ 2 := by
      have h1R : 1 ≤ (R + 1) ^ 2 := by nlinarith only [hR_nn]
      calc S.l2NormSq ϕ_R ≤ (max cf₀₂ 0 * (max ME₀ 0) ^ 2 * volK) * 1 := by linarith only [hL2_ϕ]
        _ ≤ (max cf₀₂ 0 * (max ME₀ 0) ^ 2 * volK) * (R + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left h1R (mul_nonneg (mul_nonneg (le_max_right _ _) (sq_nonneg _)) hvolK_nn)
    have hE_le : S.classicalEnergy ϕ_R ≤ M_en * (R + 1) ^ 2 := by
      unfold C83.W9.Setting.classicalEnergy
      calc S.l2NormSq (S.dbar ϕ_R) + S.l2NormSq (S.vartheta ϕ_R) + S.l2NormSq ϕ_R
          ≤ max cf₁₂ 0 * B_d * (R + 1) ^ 2 * volK +
              max cf₂₂ 0 * B_v * (R + 1) ^ 2 * volK +
              max cf₀₂ 0 * (max ME₀ 0) ^ 2 * volK * (R + 1) ^ 2 :=
            add_le_add (add_le_add hL2_db hL2_v) hL2_ϕ'
        _ = M_en * (R + 1) ^ 2 := by rw [hM_en_eq]; ring
    have h_both : ENNReal.ofReal (c_low * R ^ (2 * ε)) ≤ ENNReal.ofReal (C * S.classicalEnergy ϕ_R) :=
      htan_low.trans hsub_ϕ
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le (S.classicalEnergy_nonneg ϕ_R))] at h_both
    rw [mul_assoc]
    exact h_both.trans (mul_le_mul_of_nonneg_left hE_le hC.le)
  by_contra hgt
  obtain ⟨C_up, hCup_nn, hR_est⟩ := hest_R
  have h2ε : 0 < 2 * ε - 2 := by linarith only [hgt]
  let R : ℝ := max (max 1 (2 * r₁)) ((4 * C_up / c_low + 1) ^ (2 * ε - 2)⁻¹)
  have hR_ge : max 1 (2 * r₁) ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 * r₁))) hR_ge
  have hR1 : R + 1 ≤ 2 * R := by linarith only [le_trans (le_max_left 1 (2 * r₁)) hR_ge]
  have h_le := hR_est R hR_ge
  have h_sq : (R + 1) ^ 2 ≤ 4 * R ^ 2 := by
    calc (R + 1) ^ 2 ≤ (2 * R) ^ 2 := pow_le_pow_left₀ (by linarith only [hR_pos]) hR1 2
      _ = 4 * R ^ 2 := by ring
  have h_pow : (4 * C_up / c_low + 1) ≤ R ^ (2 * ε - 2) := by
    have hbase : 0 ≤ 4 * C_up / c_low + 1 := add_nonneg (div_nonneg (mul_nonneg (by norm_num) hCup_nn) hc_low_pos.le) zero_le_one
    calc (4 * C_up / c_low + 1)
        = ((4 * C_up / c_low + 1) ^ (2 * ε - 2)⁻¹) ^ (2 * ε - 2) := by
            rw [← Real.rpow_mul hbase, inv_mul_cancel₀ h2ε.ne', Real.rpow_one]
      _ ≤ R ^ (2 * ε - 2) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hbase _) (le_max_right _ _) h2ε.le
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR_pos
  have h_split : R ^ (2 * ε) = R ^ (2 * ε - 2) * R ^ 2 := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos]
    congr 1; ring
  have h_strict : C_up * (R + 1) ^ 2 < c_low * R ^ (2 * ε) := by
    calc C_up * (R + 1) ^ 2 ≤ C_up * (4 * R ^ 2) := mul_le_mul_of_nonneg_left h_sq hCup_nn
      _ = c_low * (4 * C_up / c_low) * R ^ 2 := by field_simp [hc_low_pos.ne']
      _ < c_low * (4 * C_up / c_low + 1) * R ^ 2 := by
          apply mul_lt_mul_of_pos_right _ hR2_pos
          exact mul_lt_mul_of_pos_left (by linarith only []) hc_low_pos
      _ ≤ c_low * R ^ (2 * ε - 2) * R ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ hR2_pos.le
          exact mul_le_mul_of_nonneg_left h_pow hc_low_pos.le
      _ = c_low * R ^ (2 * ε) := by rw [h_split]; ring
  linarith only [h_le, h_strict]

section Q1ChartHelpers

private lemma q1_vanishesNormalIntrinsic_of_DpqW9 {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {u : PQForm n p q}
    (hu_van : C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u)
    (hu_bn : ∀ z ∈ frontier S.Ω ∩ sys.Uc, C83.W9.VanishesNormalAt S z (u z)) :
    ∀ z ∈ frontier S.Ω, VanishesNormalIntrinsic S z (u z) := by
  obtain ⟨K, _, hK_sub, hK_van⟩ := hu_van
  intro z hzfr
  by_cases hzUc : z ∈ sys.Uc
  · exact (vanishesNormalIntrinsic_iff_vanishesNormalAt hzfr (S.frontier_sub_Nhd hzfr)
      (sys.Uc_sub_Vr hzUc) (u z)).mpr (hu_bn z ⟨hzfr, hzUc⟩)
  · have hznotK : z ∉ K := fun hm => hzUc (hK_sub hm).1
    have hu0 : u z = 0 := hK_van z (frontier_subset_closure hzfr) hznotK
    intro ρ Vρ _ _ om _ _ I J _
    rw [hu0]
    simp [C83.W9.coframeCoeff, C87.frameCoeff, C87.exteriorMap, FormFiber.coeff]

private lemma q1_dbar_vartheta_vanishOutside {n p q : ℕ} (S : C83.W9.Setting n)
    {K : Set (Cn n)} (hK : IsCompact K) {u : PQForm n p q}
    (hvan : ∀ z ∈ closure S.Ω, z ∉ K → u z = 0) :
    ∀ z ∈ closure S.Ω, z ∉ K → S.dbar u z = 0 ∧ S.vartheta u z = 0 := by
  intro z hzcl hznotK
  have hO_nhds : Kᶜ ∩ S.Ω ∈ 𝓝[S.Ω] z :=
    Filter.inter_mem (nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds hznotK))
      self_mem_nhdsWithin
  have hu_loc0 : ∀ w ∈ Kᶜ ∩ S.Ω, u w = 0 := fun w hw => hvan w (subset_closure hw.2) hw.1
  have hfd_coeff0 : ∀ (I : MultiIdx n p) (J : MultiIdx n q),
      Filter.Tendsto (fderiv ℝ (PQForm.coeff u I J)) (𝓝[S.Ω] z) (𝓝 0) := by
    intro I J
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hO_nhds] with w hw
    have hloc : PQForm.coeff u I J =ᶠ[𝓝 w] 0 := by
      refine Filter.eventually_of_mem
        ((hK.isClosed.isOpen_compl.inter S.isOpen_Ω).mem_nhds hw) fun y hy => ?_
      simp [PQForm.coeff, hu_loc0 y hy]
    rw [hloc.fderiv_eq]
    exact (fderiv_const_apply (E := Cn n) (0 : ℂ)).symm
  have hdbar0 : S.dbar u z = 0 := by
    apply FormFiber.ext
    intro I J
    have hfd_lim : ∀ k : Fin n, ∀ hk : k ∈ J.1,
        C83.W9.fderivLim S.Ω (PQForm.coeff u I (J.erase k hk)) z = 0 := fun k hk =>
      C83.W9.fderivLim_eq_of_tendsto hzcl (hfd_coeff0 I (J.erase k hk))
    have hdzbar_lim : ∀ k : Fin n, ∀ hk : k ∈ J.1,
        C83.W9.dzbarLim S.Ω k (PQForm.coeff u I (J.erase k hk)) z = 0 := fun k hk => by
      simp [C83.W9.dzbarLim, hfd_lim k hk]
    change PQForm.coeff (S.dbar u) I J z = 0
    simp only [C83.W9.Setting.dbar, PQForm.coeff, PQForm.ofCoeff]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
    rw [hdzbar_lim k.1 k.2, mul_zero]
  let tH : PQForm n p q := fun w => (S.kappa w : ℂ) • C83.W9.metricSharp (S.G w) (u w)
  have htH0 : ∀ w ∈ Kᶜ ∩ S.Ω, tH w = 0 := fun w hw => by
    simp [tH, hu_loc0 w hw]
  have hfd_pre0 : ∀ (I : MultiIdx n p) (k : Fin n) (K' : MultiIdx n (q - 1)),
      Filter.Tendsto (fderiv ℝ (PQForm.prependBar tH I k K')) (𝓝[S.Ω] z) (𝓝 0) := by
    intro I k K'
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [hO_nhds] with w hw
    have hloc : PQForm.prependBar tH I k K' =ᶠ[𝓝 w] 0 := by
      refine Filter.eventually_of_mem
        ((hK.isClosed.isOpen_compl.inter S.isOpen_Ω).mem_nhds hw) fun y hy => ?_
      cases q with
      | zero => exact prependBar_zero_deg tH I k K' y
      | succ r =>
        rw [prependBar_succ_eq]
        split_ifs with hk
        · rfl
        · simp [PQForm.coeff, htH0 y hy]
    rw [hloc.fderiv_eq]
    exact (fderiv_const_apply (E := Cn n) (0 : ℂ)).symm
  have hvartheta0 : S.vartheta u z = 0 := by
    unfold C83.W9.Setting.vartheta
    have hfib0 : (FormFiber.ofCoeff fun I K' =>
        -koszulSign p * ∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K') z :
        FormFiber n p (q - 1)) = 0 := by
      apply FormFiber.ext
      intro I K'
      simp only [FormFiber.coeff_ofCoeff, FormFiber.coeff_zero]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ => ?_)
      have hfd_lim := C83.W9.fderivLim_eq_of_tendsto hzcl (hfd_pre0 I k K')
      simp [C83.W9.dzLim, hfd_lim]
    change ((S.kappa z)⁻¹ : ℂ) • C83.W9.metricFlat (S.G z)
        (FormFiber.ofCoeff fun I K' =>
          -koszulSign p * ∑ k : Fin n, C83.W9.dzLim S.Ω k (PQForm.prependBar tH I k K') z) = 0
    rw [hfib0, C83.W9.metricFlat_zero, smul_zero]
  exact ⟨hdbar0, hvartheta0⟩

private lemma q1_continuousOn_tildeCoeff {n p s : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {f : PQForm n p s}
    (hf_cont : ContinuousOn f (closure S.Ω)) (I : MultiIdx n p) (J : MultiIdx n s) :
    ContinuousOn (C83.W9.tildeCoeff sys f I J) (sys.Ψ '' (sys.Uc ∩ closure S.Ω)) := by
  have hL : ∀ r c : Fin n, ContinuousOn (fun z => (C87.frameMatrix fun b => sys.L b z) r c) sys.Uc :=
    fun r c => ((EuclideanSpace.proj r : Cn n →L[ℂ] ℂ).restrictScalars ℝ).continuous.comp_continuousOn
      (sys.smooth_L c).continuousOn
  have hf_inter : ContinuousOn f (sys.Uc ∩ closure S.Ω) := hf_cont.mono Set.inter_subset_right
  have hfIJ : ∀ I' J', ContinuousOn (PQForm.coeff f I' J') (sys.Uc ∩ closure S.Ω) := fun I' J' =>
    ((EuclideanSpace.proj (I', J') : FormFiber n p s →L[ℂ] ℂ).restrictScalars ℝ).continuous.comp_continuousOn
      hf_inter
  have hcoeff_cont : ContinuousOn (sys.coeffIJ f I J) (sys.Uc ∩ closure S.Ω) := by
    have hdet1 : ∀ I' : MultiIdx n p, ContinuousOn
        (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det)
        (sys.Uc ∩ closure S.Ω) := by
      intro I'
      have heq : (fun z => ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin p, (C87.frameMatrix fun b => sys.L b z) (I'.toTuple (σ r)) (I.toTuple r) := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd _ fun r _ => (hL _ _).mono Set.inter_subset_left)
    have hdet2 : ∀ J' : MultiIdx n s, ContinuousOn
        (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det)
        (sys.Uc ∩ closure S.Ω) := by
      intro J'
      have heq : (fun z => (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det) =
          fun z => ∑ σ : Equiv.Perm (Fin s), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            ∏ r : Fin s, conj ((C87.frameMatrix fun b => sys.L b z) (J'.toTuple (σ r)) (J.toTuple r)) := by
        funext z; rw [Matrix.det_apply]
        refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
      rw [heq]
      exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
        (continuousOn_finsetProd _ fun r _ =>
          Complex.conjCLE.continuous.comp_continuousOn ((hL _ _).mono Set.inter_subset_left))
    have heq : sys.coeffIJ f I J =
        fun z => ∑ I' : MultiIdx n p, ∑ J' : MultiIdx n s,
          PQForm.coeff f I' J' z *
            ((C87.frameMatrix fun b => sys.L b z).submatrix I'.toTuple I.toTuple).det *
            (((C87.frameMatrix fun b => sys.L b z).map conj).submatrix J'.toTuple J.toTuple).det := by
      funext z
      simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, PQForm.coeff,
        C87.formFrameCoeff, C87.frameCoeff, C87.exteriorMap, mul_assoc]
    rw [heq]
    exact continuousOn_finsetSum _ fun I' _ => continuousOn_finsetSum _ fun J' _ =>
      ((hfIJ I' J').mul (hdet1 I')).mul (hdet2 J')
  have hΨinv_maps : Set.MapsTo sys.Ψinv (sys.Ψ '' (sys.Uc ∩ closure S.Ω)) (sys.Uc ∩ closure S.Ω) := by
    rintro y ⟨z, hz, rfl⟩
    rw [sys.left_inv z hz.1]
    exact hz
  have hcomp : ContinuousOn (fun y => sys.coeffIJ f I J (sys.Ψinv y))
      (sys.Ψ '' (sys.Uc ∩ closure S.Ω)) :=
    hcoeff_cont.comp (sys.smooth_Ψinv.continuousOn.mono (Set.image_mono Set.inter_subset_left))
      hΨinv_maps
  refine hcomp.congr fun y hy => ?_
  rcases hy with ⟨z, hz, rfl⟩
  have hy_im : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hz.1, rfl⟩
  have hy_le : (sys.Ψ z).2 ≤ 0 := by
    rw [sys.last_eq_r z hz.1]
    exact (S.mem_closure_iff_of_mem_Vr (sys.Uc_sub_Vr hz.1)).mp hz.2
  simp [C83.W9.tildeCoeff, hy_im, hy_le]

private lemma q1_integrableOn_pullback {n p s : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (f g : PQForm n p s)
    (hf_cont : ContinuousOn f (closure S.Ω)) (hg_cont : ContinuousOn g (closure S.Ω))
    {K : Set (Cn n)} (hK : IsCompact K) (hKO : K ⊆ sys.Uc ∩ closure S.Ω)
    (hvan : ∀ z ∈ closure S.Ω, z ∉ K → f z = 0) :
    MeasureTheory.IntegrableOn
      (fun y => (∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
        conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ))
      (C83.W9.HalfSpaceOpen n) := by
  let F : C87.ChartSpace n → ℂ := fun y =>
    (∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
      conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) * (sys.tildeKappa y : ℂ)
  have hK' : IsCompact (sys.Ψ '' K) :=
    hK.image_of_continuousOn ((sys.smooth_Ψ.continuousOn).mono (hKO.trans Set.inter_subset_left))
  have hK'_sub_cl : sys.Ψ '' K ⊆ sys.Ψ '' (sys.Uc ∩ closure S.Ω) := Set.image_mono hKO
  have hK'_sub_Uc : sys.Ψ '' K ⊆ sys.Ψ '' sys.Uc :=
    Set.image_mono (hKO.trans Set.inter_subset_left)
  have hF_cont : ContinuousOn F (sys.Ψ '' K) := by
    refine ContinuousOn.mul ?_
      ((Complex.ofRealCLM.continuous.comp_continuousOn sys.contDiffOn_tildeKappa.continuousOn).mono
        hK'_sub_Uc)
    exact continuousOn_finsetSum _ fun c _ =>
      ((q1_continuousOn_tildeCoeff sys hf_cont c.1 c.2).mono hK'_sub_cl).mul
        (Complex.conjCLE.continuous.comp_continuousOn
          ((q1_continuousOn_tildeCoeff sys hg_cont c.1 c.2).mono hK'_sub_cl))
  have hK'_int : MeasureTheory.IntegrableOn F (sys.Ψ '' K) :=
    hF_cont.integrableOn_compact hK'
  have hK'_inter_int : MeasureTheory.IntegrableOn F (sys.Ψ '' K ∩ C83.W9.HalfSpaceOpen n) :=
    hK'_int.mono_set Set.inter_subset_left
  have hsupp := supp_tildeCoeff_of_compact sys Set.Subset.rfl hK hKO hvan
  have hm_sub : MeasurableSet (sys.Ψ '' K ∩ C83.W9.HalfSpaceOpen n) :=
    hK'.measurableSet.inter (C87.isOpen_halfSpaceOpen _).measurableSet
  rw [← MeasureTheory.integrable_indicator_iff hm_sub] at hK'_inter_int
  have h_ind_eq : (sys.Ψ '' K ∩ C83.W9.HalfSpaceOpen n).indicator F =
      (C83.W9.HalfSpaceOpen n).indicator F := by
    funext y
    by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
    · by_cases hyK : y ∈ sys.Ψ '' K
      · simp [Set.indicator_of_mem, hyH, hyK]
      · simp only [Set.indicator_of_mem hyH, Set.indicator_of_notMem (show y ∉ sys.Ψ '' K ∩ C83.W9.HalfSpaceOpen n from fun h => hyK h.1)]
        have hyC : y ∈ C87.halfSpaceClosed (2 * n - 1) := le_of_lt (show y.2 < 0 from hyH)
        have hF0 : F y = 0 := by
          have hsum0 : (∑ c : FormIdx n p s, C83.W9.tildeCoeff sys f c.1 c.2 y *
              conj (C83.W9.tildeCoeff sys g c.1 c.2 y)) = 0 :=
            Finset.sum_eq_zero fun c _ => by simp [hsupp.2.2 c.1 c.2 y hyC hyK]
          simp [F, hsum0]
        exact hF0.symm
    · simp [Set.indicator_of_notMem, hyH]
  rw [h_ind_eq] at hK'_inter_int
  exact (MeasureTheory.integrable_indicator_iff
    (C87.isOpen_halfSpaceOpen _).measurableSet).mp hK'_inter_int

private lemma q1_evalChart_eq_on_halfSpace {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq : q ≤ n)
    {u : PQForm n p q} (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    (hu_van : C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u)
    {y : C87.ChartSpace n} (hyH : y ∈ C83.W9.HalfSpaceOpen n) :
    (∀ a, C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y =
      evalChartD1 S sys (chartData S sys p q) (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y) ∧
    (∀ a, C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y =
      evalChartD2 S sys (chartData S sys p q) (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y) := by
  by_cases hyO : y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω)
  · exact ⟨fun a => evalChartD1_eq_tildeCoeff_dbar S sys hp hq hu_sm hyO a,
      fun a => evalChartD2_eq_tildeCoeff_vartheta S sys hp hq hu_sm hyO a⟩
  · have hyNotUc : y ∉ sys.Ψ '' sys.Uc := by
      rintro ⟨z, hzUc, rfl⟩
      apply hyO
      refine ⟨z, ⟨hzUc, ?_⟩, rfl⟩
      change (sys.Ψ z).2 < 0 at hyH
      rw [sys.last_eq_r z hzUc] at hyH
      exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hzUc)).mpr hyH
    obtain ⟨K, hK_comp, hK_sub, hK_van⟩ := hu_van
    have hsupp := supp_tildeCoeff_of_compact sys Set.Subset.rfl hK_comp hK_sub hK_van
    have hyNotK : y ∉ sys.Ψ '' K := fun hm => hyNotUc (hsupp.2.1 hm)
    have hO_nhds : C83.W9.HalfSpaceOpen n ∩ (sys.Ψ '' K)ᶜ ∈ 𝓝 y :=
      ((C87.isOpen_halfSpaceOpen _).inter hsupp.1.isClosed.isOpen_compl).mem_nhds ⟨hyH, hyNotK⟩
    have htilde_loc0 : ∀ b : FormIdx n p q,
        C83.W9.tildeCoeff sys u b.1 b.2 =ᶠ[𝓝 y] 0 := by
      intro b
      refine Filter.eventually_of_mem hO_nhds fun y' hy' => ?_
      exact hsupp.2.2 b.1 b.2 y' (le_of_lt (show y'.2 < 0 from hy'.1)) hy'.2
    have htilde0 : ∀ b : FormIdx n p q, C83.W9.tildeCoeff sys u b.1 b.2 y = 0 := fun b =>
      (htilde_loc0 b).self_of_nhds
    have htan0 : ∀ i (b : FormIdx n p q), chartTanDeriv i (C83.W9.tildeCoeff sys u b.1 b.2) y = 0 := by
      intro i b
      have hfd0 : fderiv ℝ (C83.W9.tildeCoeff sys u b.1 b.2) y = 0 := by
        rw [(htilde_loc0 b).fderiv_eq]; exact fderiv_const_apply 0
      change fderiv ℝ (C83.W9.tildeCoeff sys u b.1 b.2) y (C87.chartBasisVec n ⟨i.1, by omega⟩) = 0
      rw [hfd0]; simp
    have hnorm0 : ∀ (b : FormIdx n p q), chartNormDeriv S.hn (C83.W9.tildeCoeff sys u b.1 b.2) y = 0 := by
      intro b
      have hfd0 : fderiv ℝ (C83.W9.tildeCoeff sys u b.1 b.2) y = 0 := by
        rw [(htilde_loc0 b).fderiv_eq]; exact fderiv_const_apply 0
      change fderiv ℝ (C83.W9.tildeCoeff sys u b.1 b.2) y
        (C87.chartBasisVec n ⟨2 * n - 1, by have := S.hn; omega⟩) = 0
      rw [hfd0]; simp
    constructor
    · intro a
      have hL : C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y = 0 := by
        simp [C83.W9.tildeCoeff, hyNotUc]
      have hR : evalChartD1 S sys (chartData S sys p q)
          (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y = 0 := by
        simp [evalChartD1, htilde0, htan0, hnorm0, Matrix.mulVec, dotProduct]
      rw [hL, hR]
    · intro a
      have hL : C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y = 0 := by
        simp [C83.W9.tildeCoeff, hyNotUc]
      have hR : evalChartD2 S sys (chartData S sys p q)
          (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y = 0 := by
        simp [evalChartD2, htilde0, htan0, hnorm0, Matrix.mulVec, dotProduct]
      rw [hL, hR]

end Q1ChartHelpers

/-- **Exit theorem (`pf-p10-kn-boundaryCoords`)**: explicit smooth chart differential matrices
for `S.dbar` and `S.vartheta`, normal algebra identity `S1ᴴ * S1 + S2ᴴ * S2 = 1`, pointwise chart
representation on `sys.Uc ∩ S.Ω`, and pullback formula for `S.Q1` on `DpqW9 S sys.Uc p q`. -/
theorem q1_chart_expression {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq : q ≤ n) :
    ∃ data : ChartDiffData n p q,
      (∀ i, ∀ a b, ContDiffOn ℝ ∞ (fun y => data.D1Tan i y a b) (sys.Ψ '' sys.Uc)) ∧
      (∀ a b, ContDiffOn ℝ ∞ (fun y => data.D1Zero y a b) (sys.Ψ '' sys.Uc)) ∧
      (∀ i, ∀ a b, ContDiffOn ℝ ∞ (fun y => data.D2Tan i y a b) (sys.Ψ '' sys.Uc)) ∧
      (∀ a b, ContDiffOn ℝ ∞ (fun y => data.D2Zero y a b) (sys.Ψ '' sys.Uc)) ∧
      (1 ≤ q → data.S1.conjTranspose * data.S1 + data.S2.conjTranspose * data.S2 = 1) ∧
      (∀ u : PQForm n p q, C83.W9.SmoothOnClosureW9 S.Ω u →
        C83.W9.VanishesOutsideCompactInClosure S.Ω sys.Uc u →
        ∀ y ∈ sys.Ψ '' (sys.Uc ∩ S.Ω),
          (∀ a, C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y =
            evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y) ∧
          (∀ a, C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y =
            evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y)) ∧
      (∀ u ϕ : PQForm n p q, u ∈ C83.W9.DpqW9 S sys.Uc p q → ϕ ∈ C83.W9.DpqW9 S sys.Uc p q →
        S.Q1 u ϕ =
          (∫ y in C83.W9.HalfSpaceOpen n,
            ((∑ a : FormIdx n p (q + 1),
                evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
                  conj (evalChartD1 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y)) +
              (∑ a : FormIdx n p (q - 1),
                evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
                  conj (evalChartD2 S sys data (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y)) +
              (∑ b : FormIdx n p q,
                C83.W9.tildeCoeff sys u b.1 b.2 y *
                  conj (C83.W9.tildeCoeff sys ϕ b.1 b.2 y))) * (sys.tildeKappa y : ℂ))) := by
  refine ⟨chartData S sys p q,
    fun i a b => contDiffOn_chartD1Tan S sys i a b,
    fun a b => contDiffOn_chartD1Zero S sys a b,
    fun i a b => contDiffOn_chartD2Tan S sys i a b,
    fun a b => contDiffOn_chartD2Zero S sys a b,
    fun hq1 => chartS1_mul_conj_add_chartS2 S.hn hq1,
    fun u hu_sm _ y hy =>
      ⟨fun a => evalChartD1_eq_tildeCoeff_dbar S sys hp hq hu_sm hy a,
       fun a => evalChartD2_eq_tildeCoeff_vartheta S sys hp hq hu_sm hy a⟩,
    ?_⟩
  intro u ϕ hu_dpq hϕ_dpq
  rcases hu_dpq with ⟨_, _, hu_sm, hu_van, hu_bn⟩
  rcases hϕ_dpq with ⟨_, _, hϕ_sm, hϕ_van, hϕ_bn⟩
  have hu_bc := q1_vanishesNormalIntrinsic_of_DpqW9 sys hu_van hu_bn
  have hϕ_bc := q1_vanishesNormalIntrinsic_of_DpqW9 sys hϕ_van hϕ_bn
  obtain ⟨hu_dom, hu_wdb, hu_dbs⟩ := smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hq hu_sm hu_bc
  obtain ⟨hϕ_dom, hϕ_wdb, hϕ_dbs⟩ := smooth_with_vanishesNormalIntrinsic_mem_domQ S hp hq hϕ_sm hϕ_bc
  have hwdb_u : S.weakDbar u =ᵐ[S.dVg.restrict S.Ω] S.dbar u :=
    W9KohnNirenberg.isWeakDbar_unique_ae (S.weakDbar_spec hu_dom.1) hu_wdb
  have hwdb_ϕ : S.weakDbar ϕ =ᵐ[S.dVg.restrict S.Ω] S.dbar ϕ :=
    W9KohnNirenberg.isWeakDbar_unique_ae (S.weakDbar_spec hϕ_dom.1) hϕ_wdb
  have hdbs_u : S.dbarStar u =ᵐ[S.dVg.restrict S.Ω] S.vartheta u :=
    W9KohnNirenberg.isDbarStar_unique_ae (S.dbarStar_spec hu_dom.2) hu_dbs
  have hdbs_ϕ : S.dbarStar ϕ =ᵐ[S.dVg.restrict S.Ω] S.vartheta ϕ :=
    W9KohnNirenberg.isDbarStar_unique_ae (S.dbarStar_spec hϕ_dom.2) hϕ_dbs
  have hQ1_eq : S.Q1 u ϕ =
      S.l2Inner (S.dbar u) (S.dbar ϕ) + S.l2Inner (S.vartheta u) (S.vartheta ϕ) + S.l2Inner u ϕ := by
    unfold C83.W9.Setting.Q1 C83.W9.Setting.Q
    rw [W9KohnNirenberg.l2Inner_congr_left hwdb_u, W9KohnNirenberg.l2Inner_congr_right hwdb_ϕ,
      W9KohnNirenberg.l2Inner_congr_left hdbs_u, W9KohnNirenberg.l2Inner_congr_right hdbs_ϕ]
  obtain ⟨Ku, hKu_comp, hKu_sub, hKu_van⟩ := hu_van
  have hdu_van := q1_dbar_vartheta_vanishOutside S hKu_comp hKu_van
  have hpull_dbar := l2Inner_pullback_chart S sys sys.isOpen_Uc Set.Subset.rfl (S.dbar u) (S.dbar ϕ)
    (fun z hzΩ hzUc => by
      have hznotK : z ∉ Ku := fun hm => hzUc (hKu_sub hm).1
      rw [(hdu_van z (subset_closure hzΩ) hznotK).1]
      simp [C83.W9.Setting.fiberInner])
    (fun y _ hyUc => by
      have hsum0 : (∑ c : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.dbar u) c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys (S.dbar ϕ) c.1 c.2 y)) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [C83.W9.tildeCoeff, hyUc]
      rw [hsum0, zero_mul])
  have hpull_vart := l2Inner_pullback_chart S sys sys.isOpen_Uc Set.Subset.rfl
    (S.vartheta u) (S.vartheta ϕ)
    (fun z hzΩ hzUc => by
      have hznotK : z ∉ Ku := fun hm => hzUc (hKu_sub hm).1
      rw [(hdu_van z (subset_closure hzΩ) hznotK).2]
      simp [C83.W9.Setting.fiberInner])
    (fun y _ hyUc => by
      have hsum0 : (∑ c : FormIdx n p (q - 1), C83.W9.tildeCoeff sys (S.vartheta u) c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys (S.vartheta ϕ) c.1 c.2 y)) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [C83.W9.tildeCoeff, hyUc]
      rw [hsum0, zero_mul])
  have hpull_u := l2Inner_pullback_chart S sys sys.isOpen_Uc Set.Subset.rfl u ϕ
    (fun z hzΩ hzUc => by
      have hznotK : z ∉ Ku := fun hm => hzUc (hKu_sub hm).1
      rw [hKu_van z (subset_closure hzΩ) hznotK]
      simp [C83.W9.Setting.fiberInner])
    (fun y _ hyUc => by
      have hsum0 : (∑ c : FormIdx n p q, C83.W9.tildeCoeff sys u c.1 c.2 y *
          conj (C83.W9.tildeCoeff sys ϕ c.1 c.2 y)) = 0 :=
        Finset.sum_eq_zero fun c _ => by simp [C83.W9.tildeCoeff, hyUc]
      rw [hsum0, zero_mul])
  have hint_dbar := q1_integrableOn_pullback S sys (S.dbar u) (S.dbar ϕ)
    (sdq_dbar_continuousOn S hu_sm) (sdq_dbar_continuousOn S hϕ_sm) hKu_comp hKu_sub
    (fun z hzcl hznotK => (hdu_van z hzcl hznotK).1)
  have hint_vart := q1_integrableOn_pullback S sys (S.vartheta u) (S.vartheta ϕ)
    (sdq_vartheta_continuousOn S hu_sm) (sdq_vartheta_continuousOn S hϕ_sm) hKu_comp hKu_sub
    (fun z hzcl hznotK => (hdu_van z hzcl hznotK).2)
  have hint_u := q1_integrableOn_pullback S sys u ϕ
    (C83.W9.SmoothOnClosureW9.continuousOn hu_sm)
    (C83.W9.SmoothOnClosureW9.continuousOn hϕ_sm) hKu_comp hKu_sub hKu_van
  rw [hQ1_eq, hpull_dbar, hpull_vart, hpull_u]
  refine (congrArg₂ (· + ·) (MeasureTheory.integral_add hint_dbar hint_vart).symm rfl).trans ?_
  refine (MeasureTheory.integral_add (hint_dbar.add hint_vart) hint_u).symm.trans ?_
  refine setIntegral_congr_fun (C87.isOpen_halfSpaceOpen _).measurableSet fun y hyH => ?_
  have heu := q1_evalChart_eq_on_halfSpace S sys hp hq hu_sm ⟨Ku, hKu_comp, hKu_sub, hKu_van⟩ hyH
  have heϕ := q1_evalChart_eq_on_halfSpace S sys hp hq hϕ_sm hϕ_van hyH
  have hd1_eq : (∑ a : FormIdx n p (q + 1), C83.W9.tildeCoeff sys (S.dbar u) a.1 a.2 y *
        conj (C83.W9.tildeCoeff sys (S.dbar ϕ) a.1 a.2 y)) =
      ∑ a : FormIdx n p (q + 1),
        evalChartD1 S sys (chartData S sys p q) (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
          conj (evalChartD1 S sys (chartData S sys p q)
            (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) :=
    Finset.sum_congr rfl fun a _ => by rw [heu.1 a, heϕ.1 a]
  have hd2_eq : (∑ a : FormIdx n p (q - 1), C83.W9.tildeCoeff sys (S.vartheta u) a.1 a.2 y *
        conj (C83.W9.tildeCoeff sys (S.vartheta ϕ) a.1 a.2 y)) =
      ∑ a : FormIdx n p (q - 1),
        evalChartD2 S sys (chartData S sys p q) (fun b => C83.W9.tildeCoeff sys u b.1 b.2) a y *
          conj (evalChartD2 S sys (chartData S sys p q)
            (fun b => C83.W9.tildeCoeff sys ϕ b.1 b.2) a y) :=
    Finset.sum_congr rfl fun a _ => by rw [heu.2 a, heϕ.2 a]
  simp only [Pi.add_apply]
  rw [hd1_eq, hd2_eq]
  ring

end IntrinsicBoundaryAndSubelliptic

end Catlin.Standard.FourierSobolev.KN.BoundaryCoords

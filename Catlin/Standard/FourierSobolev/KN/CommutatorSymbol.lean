import Mathlib
import Catlin.Standard.FourierSobolev.W9KohnNirenberg
import Catlin.Standard.FourierSobolev.TangentialMultiplier
import Catlin.Standard.FourierSobolev.W9Fourier
import Catlin.Standard.FourierSobolev.W9Seeley
import Catlin.C83.W9a.Subelliptic
import Catlin.Standard.FourierSobolev.KN.ChartSobolev
import Catlin.Standard.FourierSobolev.KN.TangentialBesselOp
import Catlin.Standard.Calculus.IntegrabilityBracket
import Catlin.Standard.Calculus.SmoothUrysohn

/-!
# Catlin.Standard.FourierSobolev.KN.CommutatorSymbol

Peetre/mean-value symbol difference bounds for `tanRegSymbol t δ m`, uniform-in-`δ > 0`
`L²(HalfSpaceOpen n)` commutator estimates `[a, χ · Λ_tan^{t, δ, m} · χ]` and
`[a ∂_{x'_i}, χ · Λ_tan^{t, δ, m} · χ]`, and smooth-cutoff invariance of
`C83.W9.scalarTangentialNormSq` (`pf-p10-kn-commutatorSymbol`).
-/

set_option autoImplicit false

open Catlin MeasureTheory Filter Topology
open scoped ContDiff ComplexConjugate ENNReal FourierTransform SchwartzMap

namespace Catlin.Standard.FourierSobolev.KN.CommutatorSymbol

section SymbolDifferenceBound

private noncomputable def tanRegReal {d : ℕ} (t δ : ℝ) (m : ℕ)
    (y : C87.TangentialSpace d) : ℝ :=
  (1 + ‖y‖ ^ 2) ^ (t / 2 : ℝ) * (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ))

private lemma tanRegSymbol_eq_ofReal {d : ℕ} (t δ : ℝ) (m : ℕ) (ξ : C87.TangentialSpace d) :
    TangentialBesselOp.tanRegSymbol (d := d) t δ m ξ = (tanRegReal (d := d) t δ m ξ : ℂ) :=
  rfl

private noncomputable def tanRegDerivG (t δ : ℝ) (m : ℕ) (q : ℝ) : ℝ :=
  (t / 2) * q ^ (t / 2 - 1) * (1 + δ * q) ^ (-(m : ℝ)) +
    q ^ (t / 2) * (δ * (-(m : ℝ)) * (1 + δ * q) ^ (-(m : ℝ) - 1))

private lemma tanRegG_hasDerivAt {t δ q : ℝ} (hq : 0 < q) (hδ : 0 ≤ δ) (m : ℕ) :
    HasDerivAt (fun q : ℝ => q ^ (t / 2) * (1 + δ * q) ^ (-(m : ℝ))) (tanRegDerivG t δ m q) q := by
  have h1 : HasDerivAt (fun q : ℝ => q ^ (t / 2)) ((t / 2) * q ^ (t / 2 - 1)) q :=
    Real.hasDerivAt_rpow_const (Or.inl hq.ne')
  have hu : HasDerivAt (fun q : ℝ => 1 + δ * q) δ q := by
    simpa using ((hasDerivAt_id q).const_mul δ).const_add 1
  have hu0 : 1 + δ * q ≠ 0 := by
    have : 0 ≤ δ * q := mul_nonneg hδ hq.le
    linarith
  have h2 : HasDerivAt (fun q : ℝ => (1 + δ * q) ^ (-(m : ℝ)))
      (δ * (-(m : ℝ)) * (1 + δ * q) ^ (-(m : ℝ) - 1)) q :=
    hu.rpow_const (Or.inl hu0)
  exact h1.mul h2

private lemma tanRegDerivG_abs_le {t δ q : ℝ} (hδ : 0 ≤ δ) (hq : 1 ≤ q) (m : ℕ) :
    |tanRegDerivG t δ m q| ≤
      (|t| + 2 * (m : ℝ)) / 2 * q ^ (t / 2 - 1) * (1 + δ * q) ^ (-(m : ℝ)) := by
  unfold tanRegDerivG
  have hq0 : 0 < q := by linarith
  have hdq : 0 ≤ δ * q := mul_nonneg hδ hq0.le
  set u := 1 + δ * q with hu
  have hu0 : 0 < u := by linarith
  set A := q ^ (t / 2 - 1) with hA
  set B := u ^ (-(m : ℝ)) with hB
  have hA0 : 0 < A := Real.rpow_pos_of_pos hq0 _
  have hB0 : 0 < B := Real.rpow_pos_of_pos hu0 _
  have e1 : q ^ (t / 2) = A * q := by
    rw [hA, Real.rpow_sub_one hq0.ne', div_mul_cancel₀ _ hq0.ne']
  have e2 : u ^ (-(m : ℝ) - 1) = B / u := by
    rw [hB, Real.rpow_sub_one hu0.ne']
  have hexpr : (t / 2) * A * B + A * q * (δ * (-(m : ℝ)) * (B / u)) =
      A * B * (t / 2 - (m : ℝ) * (δ * q / u)) := by
    field_simp [hu0.ne']
    ring
  rw [e1, e2, hexpr, abs_mul, abs_of_pos (mul_pos hA0 hB0)]
  have ht0 : 0 ≤ δ * q / u := div_nonneg hdq hu0.le
  have ht1 : δ * q / u ≤ 1 := by
    rw [div_le_one hu0]
    linarith
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have habs : |t / 2 - (m : ℝ) * (δ * q / u)| ≤ (|t| + 2 * (m : ℝ)) / 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_two, abs_mul, abs_of_nonneg hm0, abs_of_nonneg ht0]
    have hmul : (m : ℝ) * (δ * q / u) ≤ (m : ℝ) := mul_le_of_le_one_right hm0 ht1
    linarith
  calc A * B * |t / 2 - (m : ℝ) * (δ * q / u)|
      ≤ A * B * ((|t| + 2 * (m : ℝ)) / 2) :=
        mul_le_mul_of_nonneg_left habs (mul_pos hA0 hB0).le
    _ = (|t| + 2 * (m : ℝ)) / 2 * q ^ (t / 2 - 1) * (1 + δ * q) ^ (-(m : ℝ)) := by
        dsimp [A, B, u]; ring

private lemma norm_le_rpow_half {E : Type*} [NormedAddCommGroup E] (y : E) :
    ‖y‖ ≤ (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ) := by
  rw [← Real.sqrt_eq_rpow]
  have := Real.abs_le_sqrt (x := ‖y‖) (y := 1 + ‖y‖ ^ 2) (by linarith)
  rwa [abs_of_nonneg (norm_nonneg y)] at this

private lemma tanRegReal_hasFDerivAt {d : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (y : C87.TangentialSpace d) :
    ∃ L : C87.TangentialSpace d →L[ℝ] ℝ, HasFDerivAt (tanRegReal (d := d) t δ m) L y ∧
      ‖L‖ ≤ (|t| + 2 * (m : ℝ)) * (1 + ‖y‖ ^ 2) ^ ((t - 1) / 2) *
        (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ)) := by
  let S : C87.TangentialSpace d →L[ℝ] ℝ := 2 • ((innerSL ℝ) y).comp (ContinuousLinearMap.id ℝ _)
  have hQ : HasFDerivAt (fun y : C87.TangentialSpace d => 1 + ‖y‖ ^ 2) S y :=
    ((hasFDerivAt_id y).norm_sq).const_add 1
  have hg := tanRegG_hasDerivAt (t := t) (q := 1 + ‖y‖ ^ 2) (by positivity) hδ m
  have e : tanRegReal (d := d) t δ m =
      (fun q : ℝ => q ^ (t / 2) * (1 + δ * q) ^ (-(m : ℝ))) ∘
        (fun y : C87.TangentialSpace d => 1 + ‖y‖ ^ 2) := rfl
  refine ⟨tanRegDerivG t δ m (1 + ‖y‖ ^ 2) • S, e ▸ hg.comp_hasFDerivAt y hQ, ?_⟩
  have hS_norm : ‖S‖ ≤ 2 * ‖y‖ := by
    dsimp [S]
    refine norm_nsmul_le.trans ?_
    push_cast
    gcongr
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact (mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (norm_nonneg y)).trans
      (le_of_eq (mul_one _))
  have hq : (1 : ℝ) ≤ 1 + ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]
  have hq0 : (0 : ℝ) < 1 + ‖y‖ ^ 2 := by linarith
  rw [norm_smul, Real.norm_eq_abs]
  calc |tanRegDerivG t δ m (1 + ‖y‖ ^ 2)| * ‖S‖
      ≤ ((|t| + 2 * (m : ℝ)) / 2 * (1 + ‖y‖ ^ 2) ^ (t / 2 - 1) *
          (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ))) * (2 * ‖y‖) :=
        mul_le_mul (tanRegDerivG_abs_le hδ hq m) hS_norm (norm_nonneg _) (by positivity)
    _ ≤ ((|t| + 2 * (m : ℝ)) / 2 * (1 + ‖y‖ ^ 2) ^ (t / 2 - 1) *
          (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ))) * (2 * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) := by
        gcongr
        exact norm_le_rpow_half y
    _ = (|t| + 2 * (m : ℝ)) *
          ((1 + ‖y‖ ^ 2) ^ (t / 2 - 1) * (1 + ‖y‖ ^ 2) ^ (1 / 2 : ℝ)) *
          (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ)) := by ring
    _ = (|t| + 2 * (m : ℝ)) * (1 + ‖y‖ ^ 2) ^ ((t - 1) / 2) *
          (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ)) := by
        rw [← Real.rpow_add hq0]
        congr 2
        ring

private lemma one_add_norm_sq_peetre_base {E : Type*} [NormedAddCommGroup E] (y η : E) :
    1 + ‖y‖ ^ 2 ≤ 2 * (1 + ‖y - η‖ ^ 2) * (1 + ‖η‖ ^ 2) := by
  have h1 : ‖y‖ ≤ ‖y - η‖ + ‖η‖ := by
    calc ‖y‖ = ‖(y - η) + η‖ := by congr 1; abel
      _ ≤ ‖y - η‖ + ‖η‖ := norm_add_le _ _
  have h2 : ‖y‖ ^ 2 ≤ (‖y - η‖ + ‖η‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖y - η‖ - ‖η‖), mul_nonneg (sq_nonneg ‖y - η‖) (sq_nonneg ‖η‖),
    sq_nonneg ‖y - η‖, sq_nonneg ‖η‖]

private lemma peetre_rpow_general {E : Type*} [NormedAddCommGroup E] (α : ℝ) (y η : E) :
    (1 + ‖y‖ ^ 2) ^ α ≤
      (2 : ℝ) ^ |α| * (1 + ‖y - η‖ ^ 2) ^ |α| * (1 + ‖η‖ ^ 2) ^ α := by
  set Y := 1 + ‖y‖ ^ 2
  set P := 1 + ‖η‖ ^ 2
  set D := 1 + ‖y - η‖ ^ 2
  have hY0 : 0 < Y := by positivity
  have hP0 : 0 < P := by positivity
  have hD0 : 0 < D := by positivity
  by_cases hα : 0 ≤ α
  · rw [abs_of_nonneg hα]
    have hbase : Y ≤ (2 * D) * P := by
      simpa [Y, D, P, mul_assoc] using one_add_norm_sq_peetre_base y η
    have hpow := Real.rpow_le_rpow hY0.le hbase hα
    rw [Real.mul_rpow (by positivity) hP0.le, Real.mul_rpow (by positivity) hD0.le] at hpow
    exact hpow
  · have hα_lt : α < 0 := lt_of_not_ge hα
    set r := -α
    have hr0 : 0 < r := neg_pos.mpr hα_lt
    rw [abs_of_neg hα_lt]
    have hbase : P ≤ (2 * D) * Y := by
      have hsym : D = 1 + ‖η - y‖ ^ 2 := by rw [norm_sub_rev]
      rw [hsym]
      simpa [Y, D, P, mul_assoc] using one_add_norm_sq_peetre_base η y
    have hpow : P ^ r ≤ (2 * D) ^ r * Y ^ r := by
      rw [← Real.mul_rpow (by positivity) hY0.le]
      exact Real.rpow_le_rpow hP0.le hbase hr0.le
    have hYr : 0 < Y ^ r := Real.rpow_pos_of_pos hY0 r
    have hPr : 0 < P ^ r := Real.rpow_pos_of_pos hP0 r
    have hY_neg : Y ^ α = (Y ^ r)⁻¹ := by rw [show α = -r by dsimp [r]; ring, Real.rpow_neg hY0.le]
    have hP_neg : P ^ α = (P ^ r)⁻¹ := by rw [show α = -r by dsimp [r]; ring, Real.rpow_neg hP0.le]
    rw [hY_neg, hP_neg]
    change (Y ^ r)⁻¹ ≤ 2 ^ r * D ^ r * (P ^ r)⁻¹
    calc (Y ^ r)⁻¹ = P ^ r / Y ^ r * (P ^ r)⁻¹ := by field_simp
      _ ≤ (2 * D) ^ r * (P ^ r)⁻¹ := by
          gcongr
          rw [div_le_iff₀ hYr]
          exact hpow
      _ = 2 ^ r * D ^ r * (P ^ r)⁻¹ := by
          rw [Real.mul_rpow (by positivity) hD0.le]

private lemma peetre_damped_factor {E : Type*} [NormedAddCommGroup E] {δ : ℝ} (hδ : 0 ≤ δ)
    (m : ℕ) (y η : E) :
    (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ)) ≤
      (2 : ℝ) ^ (m : ℝ) * (1 + ‖y - η‖ ^ 2) ^ (m : ℝ) *
        (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)) := by
  set Y := 1 + ‖y‖ ^ 2
  set P := 1 + ‖η‖ ^ 2
  set D := 1 + ‖y - η‖ ^ 2
  have hD1 : 1 ≤ D := by dsimp [D]; linarith [sq_nonneg ‖y - η‖]
  have h2D1 : 1 ≤ 2 * D := by linarith
  have hY0 : 0 < 1 + δ * Y := by positivity
  have hP0 : 0 < 1 + δ * P := by positivity
  have hbase : P ≤ 2 * D * Y := by
    have hsym : D = 1 + ‖η - y‖ ^ 2 := by rw [norm_sub_rev]
    rw [hsym]
    simpa [Y, D, P, mul_assoc] using one_add_norm_sq_peetre_base η y
  have hlin : 1 + δ * P ≤ (2 * D) * (1 + δ * Y) := by
    calc 1 + δ * P ≤ 1 + δ * (2 * D * Y) := by gcongr
      _ = 1 + (2 * D) * (δ * Y) := by ring
      _ ≤ 2 * D + (2 * D) * (δ * Y) := by linarith
      _ = (2 * D) * (1 + δ * Y) := by ring
  have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
  have hpow : (1 + δ * P) ^ (m : ℝ) ≤ (2 * D) ^ (m : ℝ) * (1 + δ * Y) ^ (m : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hY0.le]
    exact Real.rpow_le_rpow hP0.le hlin hm0
  have hYm : 0 < (1 + δ * Y) ^ (m : ℝ) := Real.rpow_pos_of_pos hY0 _
  have hPm : 0 < (1 + δ * P) ^ (m : ℝ) := Real.rpow_pos_of_pos hP0 _
  rw [Real.rpow_neg hY0.le, Real.rpow_neg hP0.le, ← Real.mul_rpow (by positivity) (by positivity)]
  calc ((1 + δ * Y) ^ (m : ℝ))⁻¹
      = (1 + δ * P) ^ (m : ℝ) / (1 + δ * Y) ^ (m : ℝ) * ((1 + δ * P) ^ (m : ℝ))⁻¹ := by
        field_simp
    _ ≤ (2 * D) ^ (m : ℝ) * ((1 + δ * P) ^ (m : ℝ))⁻¹ := by
        gcongr
        rw [div_le_iff₀ hYm]
        exact hpow

end SymbolDifferenceBound

section UniformFourierCutoffL1

private noncomputable def dirDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (f : E → F) (x : E) : F :=
  fderiv ℝ f x v

private lemma contDiff_dirDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (dirDeriv v f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private lemma contDiff_iterate_dirDeriv {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (k : ℕ) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ ((dirDeriv v)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact contDiff_dirDeriv v ih

private lemma slice_contDiff_hasCompactSupport {n : ℕ}
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (r : ℝ) :
    ContDiff ℝ ∞ (fun x' : C87.TangentialSpace (2 * n - 1) => a (x', r)) ∧
      HasCompactSupport (fun x' : C87.TangentialSpace (2 * n - 1) => a (x', r)) := by
  refine ⟨ha_cd.comp (contDiff_id.prodMk contDiff_const), ?_⟩
  have hcomp : IsCompact (Prod.fst '' tsupport a) := ha_cs.image continuous_fst
  refine HasCompactSupport.intro hcomp fun x' hx' => ?_
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  exact hx' ⟨(x', r), hmem, rfl⟩

private lemma dirDeriv_slice_eq_coordDeriv {n : ℕ}
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a)
    (j : Fin (2 * n - 1)) (k : ℕ) (r : ℝ) (x' : C87.TangentialSpace (2 * n - 1)) :
    (FourierSobolev.coordDeriv j)^[k] (fun y' => a (y', r)) x' =
      ((dirDeriv (EuclideanSpace.single j (1 : ℝ), (0 : ℝ)))^[k] a) (x', r) := by
  let v : C87.ChartSpace n := (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))
  induction k generalizing a x' with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have heq_fn : (fun y' : C87.TangentialSpace (2 * n - 1) =>
        (FourierSobolev.coordDeriv j)^[k] (fun z' => a (z', r)) y') =
        fun y' => ((dirDeriv v)^[k] a) (y', r) :=
      funext (fun y' => ih ha_cd y')
    have hk_cd : ContDiff ℝ ∞ ((dirDeriv v)^[k] a) :=
      contDiff_iterate_dirDeriv v k ha_cd
    have h_inner : ∀ y', (FourierSobolev.coordDeriv j)
        ((FourierSobolev.coordDeriv j)^[k] (fun z' => a (z', r))) y' =
        dirDeriv v ((dirDeriv v)^[k] a) (y', r) := by
      intro y'
      change FourierSobolev.coordDeriv j (fun z' =>
        (FourierSobolev.coordDeriv j)^[k] (fun w' => a (w', r)) z') y' = _
      rw [heq_fn]
      let g := (dirDeriv v)^[k] a
      have hg_diff : DifferentiableAt ℝ g (y', r) := hk_cd.differentiable (by simp) _
      have hslice_diff : HasFDerivAt (fun z' : C87.TangentialSpace (2 * n - 1) => (z', r))
          (ContinuousLinearMap.inl ℝ (C87.TangentialSpace (2 * n - 1)) ℝ) y' :=
        (hasFDerivAt_id y').prodMk (hasFDerivAt_const r y')
      have hcomp := fderiv_comp y' hg_diff hslice_diff.differentiableAt
      rw [hslice_diff.fderiv] at hcomp
      change fderiv ℝ (g ∘ fun z' => (z', r)) y' (EuclideanSpace.single j 1) =
        fderiv ℝ g (y', r) v
      rw [hcomp, ContinuousLinearMap.comp_apply]
      rfl
    exact congrArg (fun f : C87.TangentialSpace (2 * n - 1) → ℂ => f x') (funext h_inner)

private lemma tsupport_dirDeriv_iterate_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v : E) (k : ℕ) {a : E → F} :
    tsupport ((dirDeriv v)^[k] a) ⊆ tsupport a := by
  induction k with
  | zero => exact Set.Subset.rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    intro x hx
    refine ih ?_
    have hsub : tsupport (dirDeriv v ((dirDeriv v)^[k] a)) ⊆
        tsupport ((dirDeriv v)^[k] a) := by
      refine closure_minimal (fun y hy => ?_) (isClosed_tsupport _)
      by_contra hnot
      have hev : (dirDeriv v)^[k] a =ᶠ[𝓝 y] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport ((dirDeriv v)^[k] a))ᶜ,
            (isClosed_tsupport _).isOpen_compl.mem_nhds hnot,
            fun z hz => image_eq_zero_of_notMem_tsupport hz⟩
      have hfd : fderiv ℝ ((dirDeriv v)^[k] a) y = 0 := by
        rw [hev.fderiv_eq]; simp
      apply hy
      simp [dirDeriv, hfd]
    exact hsub hx

private lemma uniform_coordDeriv_iterate_L1_bound {n : ℕ}
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (j : Fin (2 * n - 1)) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      ∫ x' : C87.TangentialSpace (2 * n - 1),
        ‖(FourierSobolev.coordDeriv j)^[k] (fun x' => a (x', r)) x'‖ ≤ C := by
  let E := C87.TangentialSpace (2 * n - 1)
  let v : C87.ChartSpace n := (EuclideanSpace.single j (1 : ℝ), (0 : ℝ))
  let g : C87.ChartSpace n → ℂ := (dirDeriv v)^[k] a
  have hg_cd : ContDiff ℝ ∞ g := contDiff_iterate_dirDeriv v k ha_cd
  have hg_tsupp : tsupport g ⊆ tsupport a := tsupport_dirDeriv_iterate_subset v k
  have hg_cs : HasCompactSupport g := ha_cs.of_isClosed_subset (isClosed_tsupport g) hg_tsupp
  have hK_comp : IsCompact (Prod.fst '' tsupport a) := ha_cs.image continuous_fst
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
  let R' := max R 0
  have hR' : Prod.fst '' tsupport a ⊆ Metric.closedBall (0 : E) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hg_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : C87.ChartSpace n, ‖g y‖ ≤ M := by
    by_cases hne : (tsupport g).Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := hg_cs.exists_isMaxOn hne hg_cd.continuous.norm.continuousOn
      refine ⟨‖g y₀‖, norm_nonneg _, fun y => ?_⟩
      by_cases hy : y ∈ tsupport g
      · exact hy₀ hy
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, le_rfl, fun y => ?_⟩
      have hy : y ∉ tsupport g := by simp [hne]
      simp [image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨M, hM0, hM⟩ := hg_bdd
  refine ⟨M * (volume : Measure E).real (Metric.closedBall (0 : E) R'),
    mul_nonneg hM0 measureReal_nonneg, fun r => ?_⟩
  have hslice_eq : (fun x' : E => ‖(FourierSobolev.coordDeriv j)^[k] (fun z' => a (z', r)) x'‖) =
      fun x' : E => ‖g (x', r)‖ := funext fun x' => by
    rw [dirDeriv_slice_eq_coordDeriv ha_cd j k r x']
  rw [hslice_eq]
  have hvan : ∀ x' : E, x' ∉ Metric.closedBall (0 : E) R' → ‖g (x', r)‖ = 0 := by
    intro x' hx'
    have hnot : (x', r) ∉ tsupport a := fun h => hx' (hR' ⟨(x', r), h, rfl⟩)
    simp [image_eq_zero_of_notMem_tsupport (fun h => hnot (hg_tsupp h))]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
  have h_int_g : IntegrableOn (fun x' : E => ‖g (x', r)‖) (Metric.closedBall (0 : E) R') volume :=
    ((hg_cd.continuous.comp (continuous_id.prodMk continuous_const)).norm.continuousOn).integrableOn_compact
      (isCompact_closedBall (0 : E) R')
  have h_int_const : IntegrableOn (fun _ : E => M) (Metric.closedBall (0 : E) R') volume :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne)
  calc ∫ x' in Metric.closedBall (0 : E) R', ‖g (x', r)‖
      ≤ ∫ _ in Metric.closedBall (0 : E) R', M :=
        setIntegral_mono h_int_g h_int_const (fun x' => hM (x', r))
    _ = M * (volume : Measure E).real (Metric.closedBall (0 : E) R') := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]

private lemma one_add_norm_sq_pow_le_sum {d : ℕ} (K : ℕ) (ξ : C87.TangentialSpace d) :
    (1 + ‖ξ‖ ^ 2) ^ K ≤ ((d : ℝ) + 1) ^ K * (1 + ∑ j : Fin d, (ξ j) ^ (2 * K)) := by
  have hnorm : ‖ξ‖ ^ 2 = ∑ j : Fin d, (ξ j) ^ 2 := by
    simpa using EuclideanSpace.real_norm_sq_eq ξ
  rw [hnorm]
  let u : Option (Fin d) → ℝ := fun o => match o with | none => 1 | some j => (ξ j) ^ 2
  have hu_nn : ∀ o : Option (Fin d), 0 ≤ u o := fun o => by
    cases o with
    | none => exact zero_le_one
    | some j => exact sq_nonneg _
  have hu_sum : 1 + ∑ j : Fin d, (ξ j) ^ 2 = ∑ o : Option (Fin d), u o := by
    rw [Fintype.sum_option]
  have hu_pow_sum : 1 + ∑ j : Fin d, (ξ j) ^ (2 * K) = ∑ o : Option (Fin d), (u o) ^ K := by
    rw [Fintype.sum_option]
    simp only [u, one_pow]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_mul]
  rw [hu_sum, hu_pow_sum]
  obtain ⟨o₀, _, ho₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty :
    (Finset.univ : Finset (Option (Fin d))).Nonempty) u
  set M := Finset.univ.sup' Finset.univ_nonempty u
  have hu_le : ∀ o : Option (Fin d), u o ≤ M := fun o => Finset.le_sup' u (Finset.mem_univ o)
  have hsum_le : ∑ o : Option (Fin d), u o ≤ ((d : ℝ) + 1) * M := by
    calc ∑ o : Option (Fin d), u o
        ≤ ∑ _ : Option (Fin d), M := Finset.sum_le_sum fun o _ => hu_le o
      _ = ((Fintype.card (Option (Fin d)) : ℕ) : ℝ) * M := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((d : ℝ) + 1) * M := by
          rw [Fintype.card_option, Fintype.card_fin]
          push_cast; ring
  have hpow_le : (∑ o : Option (Fin d), u o) ^ K ≤ ((d : ℝ) + 1) ^ K * M ^ K := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun o _ => hu_nn o) hsum_le K
  have hM_pow : M ^ K ≤ ∑ o : Option (Fin d), (u o) ^ K := by
    rw [ho₀]
    exact Finset.single_le_sum (fun o _ => pow_nonneg (hu_nn o) K) (Finset.mem_univ o₀)
  exact hpow_le.trans (mul_le_mul_of_nonneg_left hM_pow (by positivity))

private lemma uniform_one_add_norm_sq_pow_mul_fourierHat_bound {n : ℕ}
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (K : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (r : ℝ) (ξ : C87.TangentialSpace (2 * n - 1)),
      (1 + ‖ξ‖ ^ 2) ^ K * ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ ≤ A := by
  let E := C87.TangentialSpace (2 * n - 1)
  have h_zero : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ r : ℝ,
      ∫ x' : E, ‖a (x', r)‖ ≤ C₀ := by
    have hK_comp : IsCompact (Prod.fst '' tsupport a) := ha_cs.image continuous_fst
    obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : E)
    let R' := max R 0
    have hR' : Prod.fst '' tsupport a ⊆ Metric.closedBall (0 : E) R' :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    have ha_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ y : C87.ChartSpace n, ‖a y‖ ≤ M := by
      by_cases hne : (tsupport a).Nonempty
      · obtain ⟨y₀, _, hy₀⟩ := ha_cs.exists_isMaxOn hne ha_cd.continuous.norm.continuousOn
        refine ⟨‖a y₀‖, norm_nonneg _, fun y => ?_⟩
        by_cases hy : y ∈ tsupport a
        · exact hy₀ hy
        · simp [image_eq_zero_of_notMem_tsupport hy]
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        refine ⟨0, le_rfl, fun y => ?_⟩
        have hy : y ∉ tsupport a := by simp [hne]
        simp [image_eq_zero_of_notMem_tsupport hy]
    obtain ⟨M, hM0, hM⟩ := ha_bdd
    refine ⟨M * (volume : Measure E).real (Metric.closedBall (0 : E) R'),
      mul_nonneg hM0 measureReal_nonneg, fun r => ?_⟩
    have hvan : ∀ x' : E, x' ∉ Metric.closedBall (0 : E) R' → ‖a (x', r)‖ = 0 := fun x' hx' => by
      have hnot : (x', r) ∉ tsupport a := fun h => hx' (hR' ⟨(x', r), h, rfl⟩)
      simp [image_eq_zero_of_notMem_tsupport hnot]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hvan]
    have h_int_a : IntegrableOn (fun x' : E => ‖a (x', r)‖) (Metric.closedBall (0 : E) R') volume :=
      ((ha_cd.continuous.comp (continuous_id.prodMk continuous_const)).norm.continuousOn).integrableOn_compact
        (isCompact_closedBall (0 : E) R')
    have h_int_const : IntegrableOn (fun _ : E => M) (Metric.closedBall (0 : E) R') volume :=
      integrableOn_const (hs := measure_closedBall_lt_top.ne)
    calc ∫ x' in Metric.closedBall (0 : E) R', ‖a (x', r)‖
        ≤ ∫ _ in Metric.closedBall (0 : E) R', M :=
          setIntegral_mono h_int_a h_int_const (fun x' => hM (x', r))
      _ = M * (volume : Measure E).real (Metric.closedBall (0 : E) R') := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := h_zero
  choose Cj hCj_nn hCj using fun j : Fin (2 * n - 1) =>
    uniform_coordDeriv_iterate_L1_bound ha_cd ha_cs j (2 * K)
  let A : ℝ := ((2 * n - 1 : ℕ) + 1 : ℝ) ^ K * (C₀ + ∑ j : Fin (2 * n - 1), Cj j)
  have hA_nn : 0 ≤ A := by
    refine mul_nonneg (by positivity) (add_nonneg hC₀_nn (Finset.sum_nonneg fun j _ => hCj_nn j))
  refine ⟨A, hA_nn, fun r ξ => ?_⟩
  obtain ⟨hs_r, hcs_r⟩ := slice_contDiff_hasCompactSupport ha_cd ha_cs r
  have h0 : ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ ≤ C₀ :=
    (FourierSobolev.norm_fourierHat_le (fun x' => a (x', r)) ξ).trans (hC₀ r)
  have hj : ∀ j : Fin (2 * n - 1),
      (ξ j) ^ (2 * K) * ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ ≤ Cj j := by
    intro j
    have hpow_norm : (ξ j) ^ (2 * K) = ‖(Complex.I * (ξ j : ℂ)) ^ (2 * K)‖ := by
      rw [norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        pow_mul, pow_mul, sq_abs]
    rw [hpow_norm, ← norm_mul,
      ← FourierSobolev.fourierHat_coordDeriv_iterate_of_smooth_compact hs_r hcs_r j (2 * K) ξ]
    exact (FourierSobolev.norm_fourierHat_le _ ξ).trans (hCj j r)
  calc (1 + ‖ξ‖ ^ 2) ^ K * ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖
      ≤ (((2 * n - 1 : ℕ) + 1 : ℝ) ^ K * (1 + ∑ j : Fin (2 * n - 1), (ξ j) ^ (2 * K))) *
          ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ :=
        mul_le_mul_of_nonneg_right (one_add_norm_sq_pow_le_sum K ξ) (norm_nonneg _)
    _ = ((2 * n - 1 : ℕ) + 1 : ℝ) ^ K *
          (‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ +
            ∑ j : Fin (2 * n - 1), (ξ j) ^ (2 * K) *
              ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖) := by
          rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
    _ ≤ ((2 * n - 1 : ℕ) + 1 : ℝ) ^ K * (C₀ + ∑ j : Fin (2 * n - 1), Cj j) := by
          refine mul_le_mul_of_nonneg_left (add_le_add h0 (Finset.sum_le_sum fun j _ => hj j))
            (by positivity)

private lemma uniform_weighted_fourierHat_L1_bound {n : ℕ}
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℝ,
      Integrable (fun ξ : C87.TangentialSpace (2 * n - 1) =>
        (1 + ‖ξ‖ ^ 2) ^ (M / 2) * ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖)
        (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) ∧
      (∫⁻ ξ : C87.TangentialSpace (2 * n - 1),
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (M / 2)) *
          ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ₑ
        ∂(FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1)))) ≤ ENNReal.ofReal C := by
  let E := C87.TangentialSpace (2 * n - 1)
  let N : ℕ := Nat.floor (max (((2 * n - 1 : ℕ) : ℝ) + M) 0 / 2) + 1
  have hN : (Module.finrank ℝ E : ℝ) + M < 2 * (N : ℝ) := by
    rw [finrank_euclideanSpace_fin]
    have hlt := Nat.lt_floor_add_one (max (((2 * n - 1 : ℕ) : ℝ) + M) 0 / 2)
    have hN_eq : (N : ℝ) = ((Nat.floor (max (((2 * n - 1 : ℕ) : ℝ) + M) 0 / 2) : ℕ) : ℝ) + 1 := by
      dsimp only [N]
      push_cast
      rfl
    linarith [le_max_left (((2 * n - 1 : ℕ) : ℝ) + M) 0]
  obtain ⟨A, hA_nn, hA⟩ := uniform_one_add_norm_sq_pow_mul_fourierHat_bound ha_cd ha_cs N
  let C : ℝ := A * ∫ ξ : E, (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ (M - 2 * (N : ℝ))
    ∂(FourierSobolev.dbarMeasureE E)
  have hC_nn : 0 ≤ C := mul_nonneg hA_nn (integral_nonneg fun _ => by positivity)
  refine ⟨C, hC_nn, fun r => ?_⟩
  obtain ⟨hs_r, hcs_r⟩ := slice_contDiff_hasCompactSupport ha_cd ha_cs r
  have hcont : Continuous (fun ξ : E => FourierSobolev.fourierHat (fun x' => a (x', r)) ξ) :=
    FourierSobolev.continuous_fourierHat
      (FourierSobolev.integrable_of_contDiff_hasCompactSupport hs_r hcs_r)
  have hdom := Catlin.Standard.Calculus.IntegrabilityBracket.integrable_and_integral_le_of_one_add_norm_sq_pow_mul_norm_le
    (μ := FourierSobolev.dbarMeasureE E) hN hcont.aestronglyMeasurable (hA r)
  have h_eq : (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (M / 2) *
      ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖) =
      fun ξ : E => (Real.sqrt (1 + ‖ξ‖ ^ 2)) ^ M *
        ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ := by
    funext ξ
    rw [Catlin.Standard.Calculus.IntegrabilityBracket.sqrt_one_add_norm_sq_rpow_eq]
  have hint_M : Integrable (fun ξ : E => (1 + ‖ξ‖ ^ 2) ^ (M / 2) *
      ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖) (FourierSobolev.dbarMeasureE E) := by
    rw [h_eq]; exact hdom.1
  refine ⟨hint_M, ?_⟩
  have h_enorm : (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ (M / 2)) *
      ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ₑ ∂(FourierSobolev.dbarMeasureE E)) =
      ENNReal.ofReal (∫ ξ : E, (1 + ‖ξ‖ ^ 2) ^ (M / 2) *
        ‖FourierSobolev.fourierHat (fun x' => a (x', r)) ξ‖ ∂(FourierSobolev.dbarMeasureE E)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_M (Filter.Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  rw [h_enorm, h_eq]
  exact ENNReal.ofReal_le_ofReal hdom.2

end UniformFourierCutoffL1

section ScalarTangentialMul

private lemma fourierHatL2_ae_eq_fourierHatL2Isom {d : ℕ} (u : C87.L2Rd d) :
    (C83.W9.fourierHatL2 u : C87.TangentialSpace d → ℂ) =ᵐ[volume]
      (FourierSobolev.fourierHatL2Isom (C87.TangentialSpace d) u : C87.TangentialSpace d → ℂ) := by
  let E := C87.TangentialSpace d
  let T₁ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) •
      (C87.fourier d).toLinearIsometry.toContinuousLinearMap
  let T₂ : Lp ℂ 2 (volume : Measure E) →L[ℂ] Lp ℂ 2 (volume : Measure E) :=
    FourierSobolev.fourierHatL2CLE E
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (p := (2 : ℝ≥0∞)) (by norm_num)
  have heq_clm : (T₁ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) =
      (T₂ : Lp ℂ 2 (volume : Measure E) → Lp ℂ 2 (volume : Measure E)) := by
    refine hdense.equalizer T₁.continuous T₂.continuous ?_
    funext φ
    apply Lp.ext
    have hφ_toLp : SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ = φ.toLp 2 volume := rfl
    have hT₁_ae : (T₁ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ) : E → ℂ) =ᵐ[volume]
        fun ξ : E => ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) *
          ((C87.fourierSchwartz d φ : 𝓢(E, ℂ)) : E → ℂ) ξ := by
      have hsm : (T₁ (φ.toLp 2 volume) : E → ℂ) =ᵐ[volume]
          fun ξ : E => ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) *
            ((C87.fourier d (φ.toLp 2 volume) : Lp ℂ 2 volume) : E → ℂ) ξ :=
        Lp.coeFn_smul _ _
      rw [hφ_toLp]
      refine hsm.trans ?_
      rw [C87.toLp_fourierSchwartz]
      filter_upwards [(C87.fourierSchwartz d φ).coeFn_toLp 2 volume] with ξ hξ
      have hξ' : ((C87.fourierSchwartz d φ).toLp 2 volume : E → ℂ) ξ =
          (C87.fourierSchwartz d φ) ξ := hξ
      exact congrArg (((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * ·) hξ'
    have hscale : ∀ ξ : E,
        ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * ((C87.fourierSchwartz d φ : 𝓢(E, ℂ)) : E → ℂ) ξ =
          FourierSobolev.fourierHat (fun x => (φ : E → ℂ) x) ξ := by
      intro ξ
      rw [C87.fourierSchwartz_apply_eq_integral,
        C83.W9.fourierIntegralRd_eq_scale_mul_fourierHatIntegral]
      have hsc : ((Real.sqrt (2 * Real.pi)) ^ d : ℂ) * (C87.fourierScale d : ℂ) = 1 := by
        norm_cast
        unfold C87.fourierScale
        rw [← mul_pow, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_pow]
      rw [← mul_assoc, hsc, one_mul]
      rfl
    have hT₂_ae : (T₂ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ) : E → ℂ) =ᵐ[volume]
        FourierSobolev.fourierHat (fun x => (φ : E → ℂ) x) := by
      rw [hφ_toLp]
      exact (FourierSobolev.fourierHatL2CLE_ae_eq_isom (φ.toLp 2 volume)).trans
        (FourierSobolev.fourierHatL2Isom_ae_eq_fourierHat_of_schwartz φ)
    filter_upwards [hT₁_ae, hT₂_ae] with ξ h1 h2
    change (T₁ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ) : E → ℂ) ξ =
      (T₂ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure E) φ) : E → ℂ) ξ
    rw [h1, hscale ξ, ← h2]
  have hu := congrFun heq_clm u
  have hT₁_u : (T₁ u : E → ℂ) =ᵐ[volume] C83.W9.fourierHatL2 u := by
    filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * Real.pi)) ^ d : ℂ)
      ((C87.fourier d).toLinearIsometry.toContinuousLinearMap u)] with ξ hξ
    exact hξ
  have hT₂_u : (T₂ u : E → ℂ) =ᵐ[volume] (FourierSobolev.fourierHatL2Isom E u : E → ℂ) :=
    FourierSobolev.fourierHatL2CLE_ae_eq_isom u
  filter_upwards [hT₁_u, hT₂_u] with ξ h1 h2
  rw [← h1, hu, h2]

private lemma sliceTangentialNormSq_eq_fourierHatL2Isom {d : ℕ} (t : ℝ)
    {g : C87.TangentialSpace d → ℂ} (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    C83.W9.sliceTangentialNormSq t g =
      ∫⁻ ξ : C87.TangentialSpace d,
        ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) *
          ‖(FourierSobolev.fourierHatL2Isom (C87.TangentialSpace d) (hg.toLp g) :
            C87.TangentialSpace d → ℂ) ξ‖ₑ ^ 2
        ∂(FourierSobolev.dbarMeasureE (C87.TangentialSpace d)) := by
  classical
  unfold C83.W9.sliceTangentialNormSq
  rw [dite_eq_left_of_eq_true (eq_true hg)]
  have hdbar : C83.W9.dbarMeasure d = FourierSobolev.dbarMeasureE (C87.TangentialSpace d) := by
    unfold C83.W9.dbarMeasure FourierSobolev.dbarMeasureE
    rw [finrank_euclideanSpace_fin]
  rw [hdbar]
  refine lintegral_congr_ae ?_
  have hae := FourierSobolev.ae_eq_dbarMeasureE_iff.mpr
    (fourierHatL2_ae_eq_fourierHatL2Isom (hg.toLp g))
  filter_upwards [hae] with ξ hξ
  rw [hξ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma sliceTangentialNormSq_mul_le {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (g : C87.TangentialSpace (2 * n - 1) → ℂ),
      C83.W9.sliceTangentialNormSq t (fun x' => a (x', r) * g x') ≤
        ENNReal.ofReal C * C83.W9.sliceTangentialNormSq t g := by
  let E := C87.TangentialSpace (2 * n - 1)
  obtain ⟨Ca, _, hCa⟩ := uniform_weighted_fourierHat_L1_bound ha_cd ha_cs t
  have ha_bdd : ∃ Ma : ℝ, 0 ≤ Ma ∧ ∀ y : C87.ChartSpace n, ‖a y‖ ≤ Ma := by
    by_cases hne : (tsupport a).Nonempty
    · obtain ⟨y₀, _, hy₀⟩ := ha_cs.exists_isMaxOn hne ha_cd.continuous.norm.continuousOn
      refine ⟨‖a y₀‖, norm_nonneg _, fun y => ?_⟩
      by_cases hy : y ∈ tsupport a
      · exact hy₀ hy
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨0, le_rfl, fun y => ?_⟩
      have hy : y ∉ tsupport a := by simp [hne]
      simp [image_eq_zero_of_notMem_tsupport hy]
  obtain ⟨Ma, hMa_nn, hMa⟩ := ha_bdd
  let C : ℝ := max 1 (2 ^ t * Ca ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, fun r g => ?_⟩
  by_cases hg : MeasureTheory.MemLp g 2 (volume : Measure E)
  · obtain ⟨hs_r, hcs_r⟩ := slice_contDiff_hasCompactSupport ha_cd ha_cs r
    have hag_mem : MeasureTheory.MemLp (fun x' : E => a (x', r) * g x') 2 (volume : Measure E) := by
      have haesm : AEStronglyMeasurable (fun x' : E => a (x', r) * g x') volume :=
        hs_r.continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable
      refine MemLp.of_le_mul (c := Ma) hg haesm ?_
      filter_upwards with x'
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hMa (x', r)) (norm_nonneg _)
    rw [sliceTangentialNormSq_eq_fourierHatL2Isom t hag_mem,
      sliceTangentialNormSq_eq_fourierHatL2Isom t hg]
    let μ := FourierSobolev.dbarMeasureE E
    let w_t : E → ℝ := fun ξ => (1 + ‖ξ‖ ^ 2) ^ (t / 2)
    have hw_sq : ∀ ξ : E, (1 + ‖ξ‖ ^ 2) ^ t = w_t ξ ^ 2 := fun ξ => by
      dsimp [w_t]
      rw [← Real.rpow_natCast ((1 + ‖ξ‖ ^ 2) ^ (t / 2)) 2, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    have hw_cont : Continuous w_t :=
      Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
        (fun ξ => Or.inl (ne_of_gt (by positivity : 0 < 1 + ‖ξ‖ ^ 2)))
    let F' : E → ℝ≥0∞ := fun η =>
      ENNReal.ofReal ((2 : ℝ) ^ (t / 2) * w_t η) *
        ‖FourierSobolev.fourierHat (fun x' => a (x', r)) η‖ₑ
    let G' : E → ℝ≥0∞ := fun ζ =>
      ENNReal.ofReal (w_t ζ) *
        ‖(FourierSobolev.fourierHatL2Isom E (hg.toLp g) : E → ℂ) ζ‖ₑ
    have hF'_meas : AEMeasurable F' μ := by
      have hhat_cont : Continuous (FourierSobolev.fourierHat (fun x' => a (x', r))) :=
        FourierSobolev.continuous_fourierHat
          (FourierSobolev.integrable_of_contDiff_hasCompactSupport hs_r hcs_r)
      have h1 : Measurable (fun η : E => ENNReal.ofReal ((2 : ℝ) ^ (t / 2) * w_t η)) :=
        (continuous_const.mul hw_cont).measurable.ennreal_ofReal
      exact (h1.mul hhat_cont.measurable.enorm).aemeasurable
    have hG'_meas : AEMeasurable G' μ :=
      (hw_cont.measurable.ennreal_ofReal).aemeasurable.mul (Lp.aestronglyMeasurable _).enorm
    have hpeetre : ∀ ξ ζ : E, w_t ξ ≤ (2 : ℝ) ^ (t / 2) * w_t (ξ - ζ) * w_t ζ := fun ξ ζ => by
      have hbase := one_add_norm_sq_peetre_base ξ ζ
      have hpow := Real.rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ t / 2)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at hpow
      exact hpow
    have hconv := FourierSobolev.ae_eq_dbarMeasureE_iff.mpr
      (FourierSobolev.fourierHatL2Isom_mul_eq_convIntegral_ae_of_smooth_compact hs_r hcs_r hg hag_mem)
    have hpt : (fun ξ : E => ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) *
        ‖(FourierSobolev.fourierHatL2Isom E (hag_mem.toLp (fun x' => a (x', r) * g x')) :
          E → ℂ) ξ‖ₑ ^ 2) ≤ᵐ[μ]
        fun ξ : E => (∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂μ) ^ 2 := by
      filter_upwards [hconv] with ξ hξ
      rw [hw_sq ξ, ENNReal.ofReal_pow (by positivity), ← mul_pow]
      refine pow_le_pow_left' ?_ 2
      rw [hξ]
      calc ENNReal.ofReal (w_t ξ) *
            ‖∫ ζ : E, FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
              (FourierSobolev.fourierHatL2Isom E (hg.toLp g) : E → ℂ) ζ ∂μ‖ₑ
          ≤ ENNReal.ofReal (w_t ξ) *
              ∫⁻ ζ : E, ‖FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
                (FourierSobolev.fourierHatL2Isom E (hg.toLp g) : E → ℂ) ζ‖ₑ ∂μ :=
            mul_le_mul_of_nonneg_left (enorm_integral_le_lintegral_enorm _) zero_le
        _ = ∫⁻ ζ : E, ENNReal.ofReal (w_t ξ) *
              (‖FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ)‖ₑ *
                ‖(FourierSobolev.fourierHatL2Isom E (hg.toLp g) : E → ℂ) ζ‖ₑ) ∂μ := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_congr fun ζ => by rw [enorm_mul]
        _ ≤ ∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂μ := by
            refine lintegral_mono fun ζ => ?_
            have hle := ENNReal.ofReal_le_ofReal (hpeetre ξ ζ)
            rw [ENNReal.ofReal_mul (by positivity)] at hle
            calc ENNReal.ofReal (w_t ξ) *
                  (‖FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ)‖ₑ *
                    ‖(FourierSobolev.fourierHatL2Isom E (hg.toLp g) : E → ℂ) ζ‖ₑ)
                ≤ (ENNReal.ofReal ((2 : ℝ) ^ (t / 2) * w_t (ξ - ζ)) * ENNReal.ofReal (w_t ζ)) *
                    (‖FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ)‖ₑ *
                      ‖(FourierSobolev.fourierHatL2Isom E (hg.toLp g) : E → ℂ) ζ‖ₑ) :=
                  mul_le_mul_of_nonneg_right hle zero_le
              _ = F' (ξ - ζ) * G' ζ := by dsimp [F', G']; ring
    have hL1_le : (∫⁻ η : E, F' η ∂μ) ≤ ENNReal.ofReal ((2 : ℝ) ^ (t / 2) * Ca) := by
      have hF'_eq : (fun η : E => F' η) = fun η =>
          ENNReal.ofReal ((2 : ℝ) ^ (t / 2)) *
            (ENNReal.ofReal (w_t η) * ‖FourierSobolev.fourierHat (fun x' => a (x', r)) η‖ₑ) := by
        ext η
        dsimp [F']
        rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
      rw [hF'_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
      exact mul_le_mul_of_nonneg_left (hCa r).2 zero_le
    have hL1_sq : (∫⁻ η : E, F' η ∂μ) ^ 2 ≤ ENNReal.ofReal C := by
      have hsq1 := pow_le_pow_left' hL1_le 2
      have heq_sq : (ENNReal.ofReal ((2 : ℝ) ^ (t / 2) * Ca)) ^ 2 = ENNReal.ofReal (2 ^ t * Ca ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity), mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (t / 2)) 2,
          ← Real.rpow_mul (by norm_num)]
        congr 2; ring
      rw [heq_sq] at hsq1
      exact hsq1.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    have hG2_eq : (∫⁻ ζ : E, G' ζ ^ 2 ∂μ) =
        ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ t) *
          ‖(FourierSobolev.fourierHatL2Isom E (hg.toLp g) : E → ℂ) ζ‖ₑ ^ 2 ∂μ := by
      refine lintegral_congr fun ζ => ?_
      dsimp [G']
      rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), ← hw_sq ζ]
    calc (∫⁻ ξ : E, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ t) *
          ‖(FourierSobolev.fourierHatL2Isom E (hag_mem.toLp (fun x' => a (x', r) * g x')) :
            E → ℂ) ξ‖ₑ ^ 2 ∂μ)
        ≤ ∫⁻ ξ : E, (∫⁻ ζ : E, F' (ξ - ζ) * G' ζ ∂μ) ^ 2 ∂μ := lintegral_mono_ae hpt
      _ ≤ (∫⁻ η : E, F' η ∂μ) ^ 2 * ∫⁻ ζ : E, G' ζ ^ 2 ∂μ :=
          FourierSobolev.lintegral_convolution_sq_le hF'_meas hG'_meas
      _ ≤ ENNReal.ofReal C * ∫⁻ ζ : E, G' ζ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right hL1_sq zero_le
      _ = ENNReal.ofReal C * ∫⁻ ζ : E, ENNReal.ofReal ((1 + ‖ζ‖ ^ 2) ^ t) *
            ‖(FourierSobolev.fourierHatL2Isom E (hg.toLp g) : E → ℂ) ζ‖ₑ ^ 2 ∂μ := by
          rw [hG2_eq]
  · have htop : C83.W9.sliceTangentialNormSq t g = ⊤ := by
      unfold C83.W9.sliceTangentialNormSq
      simp [hg]
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top

end ScalarTangentialMul

section SymbolAndCommutatorEstimates

theorem tanRegSymbol_diff_bound {d : ℕ} (t : ℝ) (m : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (ξ η : C87.TangentialSpace d) :
    ‖TangentialBesselOp.tanRegSymbol (d := d) t δ m ξ -
        TangentialBesselOp.tanRegSymbol (d := d) t δ m η‖ ≤
      (|t| + 2 * (m : ℝ)) * (2 : ℝ) ^ (|t - 1| / 2 + (m : ℝ)) *
        ‖ξ - η‖ * (1 + ‖ξ - η‖ ^ 2) ^ (|t - 1| / 2 + (m : ℝ)) *
        ‖TangentialBesselOp.tanRegSymbol (d := d) (t - 1) δ m η‖ := by
  rw [tanRegSymbol_eq_ofReal, tanRegSymbol_eq_ofReal, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, tanRegSymbol_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (by unfold tanRegReal; positivity)]
  choose L hL hLn using fun y : C87.TangentialSpace d => tanRegReal_hasFDerivAt (d := d) t hδ m y
  have hmem : ∀ y ∈ segment ℝ η ξ, ‖y - η‖ ≤ ‖ξ - η‖ := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
  have hexp_abs : |(t - 1) / 2| = |t - 1| / 2 := by
    rw [abs_div, abs_two]
  have hbound : ∀ y ∈ segment ℝ η ξ,
      ‖L y‖ ≤ (|t| + 2 * (m : ℝ)) * (2 : ℝ) ^ (|t - 1| / 2 + (m : ℝ)) *
        (1 + ‖ξ - η‖ ^ 2) ^ (|t - 1| / 2 + (m : ℝ)) * tanRegReal (d := d) (t - 1) δ m η := by
    intro y hy
    have hD : 1 + ‖y - η‖ ^ 2 ≤ 1 + ‖ξ - η‖ ^ 2 := by
      gcongr
      exact hmem y hy
    have h1 := peetre_rpow_general ((t - 1) / 2) y η
    rw [hexp_abs] at h1
    have h2 := peetre_damped_factor hδ m y η
    have hD1 : (1 + ‖y - η‖ ^ 2) ^ (|t - 1| / 2) ≤ (1 + ‖ξ - η‖ ^ 2) ^ (|t - 1| / 2) :=
      Real.rpow_le_rpow (by positivity) hD (by positivity)
    have hD2 : (1 + ‖y - η‖ ^ 2) ^ (m : ℝ) ≤ (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ) :=
      Real.rpow_le_rpow (by positivity) hD (Nat.cast_nonneg m)
    have h1' : (1 + ‖y‖ ^ 2) ^ ((t - 1) / 2) ≤
        (2 : ℝ) ^ (|t - 1| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|t - 1| / 2) *
          (1 + ‖η‖ ^ 2) ^ ((t - 1) / 2) :=
      h1.trans (by gcongr)
    have h2' : (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ)) ≤
        (2 : ℝ) ^ (m : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ) *
          (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ)) :=
      h2.trans (by gcongr)
    refine (hLn y).trans ?_
    calc (|t| + 2 * (m : ℝ)) * (1 + ‖y‖ ^ 2) ^ ((t - 1) / 2) *
          (1 + δ * (1 + ‖y‖ ^ 2)) ^ (-(m : ℝ))
        ≤ (|t| + 2 * (m : ℝ)) *
            ((2 : ℝ) ^ (|t - 1| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (|t - 1| / 2) *
              (1 + ‖η‖ ^ 2) ^ ((t - 1) / 2)) *
            ((2 : ℝ) ^ (m : ℝ) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ) *
              (1 + δ * (1 + ‖η‖ ^ 2)) ^ (-(m : ℝ))) := by
          gcongr
      _ = (|t| + 2 * (m : ℝ)) * ((2 : ℝ) ^ (|t - 1| / 2) * (2 : ℝ) ^ (m : ℝ)) *
            ((1 + ‖ξ - η‖ ^ 2) ^ (|t - 1| / 2) * (1 + ‖ξ - η‖ ^ 2) ^ (m : ℝ)) *
            tanRegReal (d := d) (t - 1) δ m η := by
          unfold tanRegReal; ring
      _ = (|t| + 2 * (m : ℝ)) * (2 : ℝ) ^ (|t - 1| / 2 + (m : ℝ)) *
            (1 + ‖ξ - η‖ ^ 2) ^ (|t - 1| / 2 + (m : ℝ)) *
            tanRegReal (d := d) (t - 1) δ m η := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
            ← Real.rpow_add (by positivity : 0 < 1 + ‖ξ - η‖ ^ 2)]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hL y).hasFDerivWithinAt) hbound (convex_segment η ξ)
    (left_mem_segment ℝ η ξ) (right_mem_segment ℝ η ξ)
  rw [Real.norm_eq_abs] at hmvt
  refine hmvt.trans_eq ?_
  ring

theorem scalarTangentialNormSq_mul_cutoff_lt_top {n : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    {f : C87.ChartSpace n → ℂ} (hf : C83.W9.scalarTangentialNormSq t f < ⊤) :
    C83.W9.scalarTangentialNormSq t (fun y => a y * f y) < ⊤ := by
  obtain ⟨C, _, hC⟩ := sliceTangentialNormSq_mul_le ht ha_cd ha_cs
  have hle : C83.W9.scalarTangentialNormSq t (fun y => a y * f y) ≤
      ENNReal.ofReal C * C83.W9.scalarTangentialNormSq t f := by
    unfold C83.W9.scalarTangentialNormSq
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun r => hC r (fun x' => f (x', r))
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

end SymbolAndCommutatorEstimates

section GlobalCommutator

private lemma halfSpaceOpen_eq (n : ℕ) :
    C83.W9.HalfSpaceOpen n = (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iio (0 : ℝ) := by
  ext y
  simp [C83.W9.HalfSpaceOpen, C87.halfSpaceOpen]

private lemma measurableSet_halfSpaceOpen (n : ℕ) :
    MeasurableSet (C83.W9.HalfSpaceOpen n) := by
  rw [halfSpaceOpen_eq]
  exact MeasurableSet.univ.prod measurableSet_Iio

private lemma volume_restrict_halfSpaceOpen (n : ℕ) :
    (volume : Measure (C87.ChartSpace n)).restrict (C83.W9.HalfSpaceOpen n) =
      (volume : Measure (C87.TangentialSpace (2 * n - 1))).prod
        ((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ))) := by
  rw [halfSpaceOpen_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

private lemma memLp_sq_norm_toLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ENNReal.ofReal (‖hf.toLp f‖ ^ 2) = ∫⁻ a : α, ‖f a‖ₑ ^ 2 ∂μ := by
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top _).ne,
    eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

private lemma memLp_to_lintegral_enorm_sq_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ a : α, ‖f a‖ₑ ^ 2 ∂μ < ⊤ := by
  rw [← memLp_sq_norm_toLp hf]
  exact ENNReal.ofReal_lt_top

private lemma enorm_mul_sq_le_of_norm_le {c : ℝ} (hc : 0 ≤ c) {z w : ℂ} (hz : ‖z‖ ≤ c) :
    ‖z * w‖ₑ ^ 2 ≤ ENNReal.ofReal (c ^ 2) * ‖w‖ₑ ^ 2 := by
  rw [enorm_mul, mul_pow, ENNReal.ofReal_pow hc]
  gcongr
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal hz

private lemma schwartz_chart_memLp {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    MemLp (φ : C87.ChartSpace n → ℂ) 2 (volume : Measure (C87.ChartSpace n)) := by
  have hlp : MemLp ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1)) φ :
      ChartSobolev.ChartLp2 n → ℂ)) 2 (volume : Measure (ChartSobolev.ChartLp2 n)) :=
    SchwartzMap.memLp _ 2 volume
  have hcomp := hlp.comp_measurePreserving
    (WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ)
  simpa [Function.comp_def, TangentialMultiplier.toLp2Schwartz_apply] using hcomp

private lemma hasCompactSupport_bounded {E : Type*} [TopologicalSpace E]
    {a : E → ℂ} (ha_cd : Continuous a) (ha_cs : HasCompactSupport a) :
    ∃ Ma : ℝ, 0 ≤ Ma ∧ ∀ y : E, ‖a y‖ ≤ Ma := by
  by_cases hne : (tsupport a).Nonempty
  · obtain ⟨y₀, _, hy₀⟩ := ha_cs.exists_isMaxOn hne ha_cd.norm.continuousOn
    refine ⟨‖a y₀‖, norm_nonneg _, fun y => ?_⟩
    by_cases hy : y ∈ tsupport a
    · exact hy₀ hy
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨0, le_rfl, fun y => ?_⟩
    have hy : y ∉ tsupport a := by simp [hne]
    simp [image_eq_zero_of_notMem_tsupport hy]

private lemma tanRegSymbol_norm_le {d : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) (ξ : C87.TangentialSpace d) :
    ‖TangentialBesselOp.tanRegSymbol (d := d) t δ m ξ‖ ≤ max 1 (δ ^ (-(t / 2))) := by
  rw [tanRegSymbol_eq_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (by unfold tanRegReal; positivity)]
  unfold tanRegReal
  set q : ℝ := 1 + ‖ξ‖ ^ 2
  have hq1 : 1 ≤ q := by dsimp [q]; linarith [sq_nonneg ‖ξ‖]
  have hdq1 : 1 ≤ 1 + δ * q := by linarith [mul_nonneg hδ.le (by linarith : 0 ≤ q)]
  by_cases ht : t ≤ 0
  · have h1 : q ^ (t / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq1 (by linarith)
    have h2 : (1 + δ * q) ^ (-(m : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hdq1 (by linarith [Nat.cast_nonneg (α := ℝ) m])
    have hmul : q ^ (t / 2) * (1 + δ * q) ^ (-(m : ℝ)) ≤ 1 * 1 :=
      mul_le_mul h1 h2 (by positivity) zero_le_one
    linarith [le_max_left (1 : ℝ) (δ ^ (-(t / 2)))]
  · have ht_pos : 0 < t := lt_of_not_ge ht
    have h_m : (1 + δ * q) ^ (-(m : ℝ)) ≤ (1 + δ * q) ^ (-(t / 2)) :=
      Real.rpow_le_rpow_of_exponent_le hdq1 (by linarith)
    have hq_le : q ≤ δ⁻¹ * (1 + δ * q) := by
      rw [mul_add, inv_mul_cancel_left₀ hδ.ne']
      linarith [inv_nonneg.mpr hδ.le]
    have hq_pow : q ^ (t / 2) ≤ δ ^ (-(t / 2)) * (1 + δ * q) ^ (t / 2) := by
      calc q ^ (t / 2)
          ≤ (δ⁻¹ * (1 + δ * q)) ^ (t / 2) :=
            Real.rpow_le_rpow (by linarith) hq_le (by linarith)
        _ = (δ⁻¹) ^ (t / 2) * (1 + δ * q) ^ (t / 2) :=
            Real.mul_rpow (inv_nonneg.mpr hδ.le) (by linarith)
        _ = δ ^ (-(t / 2)) * (1 + δ * q) ^ (t / 2) := by
            rw [Real.inv_rpow hδ.le, Real.rpow_neg hδ.le]
    calc q ^ (t / 2) * (1 + δ * q) ^ (-(m : ℝ))
        ≤ (δ ^ (-(t / 2)) * (1 + δ * q) ^ (t / 2)) * (1 + δ * q) ^ (-(t / 2)) :=
          mul_le_mul hq_pow h_m (by positivity) (by positivity)
      _ = δ ^ (-(t / 2)) * ((1 + δ * q) ^ (t / 2) * (1 + δ * q) ^ (-(t / 2))) := by ring
      _ = δ ^ (-(t / 2)) * (1 + δ * q) ^ ((t / 2) + (-(t / 2))) := by
          rw [← Real.rpow_add (by linarith)]
      _ = δ ^ (-(t / 2)) := by simp
      _ ≤ max 1 (δ ^ (-(t / 2))) := le_max_right _ _

private lemma dbarMeasureE_eq_smul (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    FourierSobolev.dbarMeasureE E =
      ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ Module.finrank ℝ E) • (volume : Measure E) :=
  rfl

private lemma fourierInvHat_eq_fourierHat_neg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (g : E → ℂ) (x : E) :
    FourierSobolev.fourierInvHat g x =
      FourierSobolev.fourierHat
        (fun η => (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) * g (-η)) x := by
  unfold FourierSobolev.fourierInvHat FourierSobolev.fourierHat
  rw [dbarMeasureE_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  rw [← integral_neg_eq_self (fun ξ : E => Complex.exp (Complex.I * ↑(inner ℝ x ξ)) * g ξ) volume]
  rw [← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun η => ?_)
  simp only [Complex.real_smul]
  rw [inner_neg_right, real_inner_comm x η]
  push_cast
  ring_nf

private lemma lintegral_enorm_sq_fourierInvHat_eq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg1 : Integrable g (FourierSobolev.dbarMeasureE E))
    (hg2 : MemLp g 2 (FourierSobolev.dbarMeasureE E)) :
    MemLp (FourierSobolev.fourierInvHat g) 2 (volume : Measure E) ∧
      ∫⁻ x : E, ‖FourierSobolev.fourierInvHat g x‖ₑ ^ 2 ∂volume =
        ∫⁻ ξ : E, ‖g ξ‖ₑ ^ 2 ∂(FourierSobolev.dbarMeasureE E) := by
  let c : ℝ := (2 * Real.pi)⁻¹ ^ Module.finrank ℝ E
  have hc_pos : 0 < c := by dsimp [c]; positivity
  let g_sym : E → ℂ := fun η => (c : ℂ) * g (-η)
  have hinv_eq : FourierSobolev.fourierInvHat g = FourierSobolev.fourierHat g_sym :=
    funext fun x => fourierInvHat_eq_fourierHat_neg g x
  have hg1_vol : Integrable g (volume : Measure E) := by
    rw [dbarMeasureE_eq_smul] at hg1
    exact (integrable_smul_measure (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top).mp hg1
  have hg1_neg : Integrable (fun η => g (-η)) (volume : Measure E) :=
    ((Measure.measurePreserving_neg (volume : Measure E)).integrable_comp_emb
      (Homeomorph.neg E).measurableEmbedding).mpr hg1_vol
  have hg_sym1 : Integrable g_sym (volume : Measure E) := hg1_neg.const_mul (c : ℂ)
  have hg2_vol : MemLp g 2 (volume : Measure E) :=
    FourierSobolev.memLp_volume_of_memLp_dbar E hg2
  have hg2_neg : MemLp (fun η => g (-η)) 2 (volume : Measure E) :=
    hg2_vol.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure E))
  have hg_sym2 : MemLp g_sym 2 (volume : Measure E) := hg2_neg.const_mul (c : ℂ)
  have hmem_dbar : MemLp (FourierSobolev.fourierInvHat g) 2 (FourierSobolev.dbarMeasureE E) := by
    rw [hinv_eq]
    exact FourierSobolev.memLp_two_fourierHat_of_integrable hg_sym1 hg_sym2
  have hmem_vol : MemLp (FourierSobolev.fourierInvHat g) 2 (volume : Measure E) :=
    FourierSobolev.memLp_volume_of_memLp_dbar E hmem_dbar
  refine ⟨hmem_vol, ?_⟩
  have hpl := FourierSobolev.plancherel_norm_sq_of_integrable hg_sym1 hg_sym2
  rw [← hinv_eq] at hpl
  have h_lhs : ∫ η : E, ‖g_sym η‖ ^ 2 ∂volume =
      c * ∫ ξ : E, ‖g ξ‖ ^ 2 ∂(FourierSobolev.dbarMeasureE E) := by
    have hpt : (fun η : E => ‖g_sym η‖ ^ 2) = fun η => c ^ 2 * ‖g (-η)‖ ^ 2 := by
      ext η
      dsimp [g_sym]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, mul_pow]
    rw [hpt, integral_const_mul, integral_neg_eq_self (fun η : E => ‖g η‖ ^ 2) volume]
    rw [dbarMeasureE_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
    ring
  have h_rhs : ∫ x : E, ‖FourierSobolev.fourierInvHat g x‖ ^ 2 ∂(FourierSobolev.dbarMeasureE E) =
      c * ∫ x : E, ‖FourierSobolev.fourierInvHat g x‖ ^ 2 ∂volume := by
    rw [dbarMeasureE_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal hc_pos.le, smul_eq_mul]
  rw [h_lhs, h_rhs] at hpl
  have heq_real : ∫ x : E, ‖FourierSobolev.fourierInvHat g x‖ ^ 2 ∂volume =
      ∫ ξ : E, ‖g ξ‖ ^ 2 ∂(FourierSobolev.dbarMeasureE E) :=
    (mul_left_cancel₀ hc_pos.ne' hpl).symm
  have h_int_inv : Integrable (fun x : E => ‖FourierSobolev.fourierInvHat g x‖ ^ 2) volume :=
    hmem_vol.norm.integrable_sq
  have h_int_g : Integrable (fun ξ : E => ‖g ξ‖ ^ 2) (FourierSobolev.dbarMeasureE E) :=
    hg2.norm.integrable_sq
  have hL : ∫⁻ x : E, ‖FourierSobolev.fourierInvHat g x‖ₑ ^ 2 ∂volume =
      ENNReal.ofReal (∫ x : E, ‖FourierSobolev.fourierInvHat g x‖ ^ 2 ∂volume) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int_inv (Filter.Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun x => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hR : ∫⁻ ξ : E, ‖g ξ‖ₑ ^ 2 ∂(FourierSobolev.dbarMeasureE E) =
      ENNReal.ofReal (∫ ξ : E, ‖g ξ‖ ^ 2 ∂(FourierSobolev.dbarMeasureE E)) := by
    rw [ofReal_integral_eq_lintegral_ofReal h_int_g (Filter.Eventually.of_forall fun _ => by positivity)]
    refine lintegral_congr fun ξ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hL, hR, heq_real]

private lemma tanBesselL2_memLp_halfSpace {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {u : C87.ChartSpace n → ℂ}
    (hu : MemLp u 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    MemLp (TangentialBesselOp.tanBesselL2 t δ m u) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let H := C83.W9.HalfSpaceOpen n
  let uR : C87.ChartSpace n → ℂ := fun w => if w.2 ∈ Set.Iio (0 : ℝ) then u w else 0
  have huR_ind : uR = H.indicator u := by
    ext w
    simp [uR, H, halfSpaceOpen_eq, Set.indicator_apply]
  have huR_mem : MemLp uR 2 (volume : Measure (C87.ChartSpace n)) := by
    rw [huR_ind]
    exact (memLp_indicator_iff_restrict (measurableSet_halfSpaceOpen n)).mpr hu
  by_cases h1 :
      AEStronglyMeasurable uR volume ∧
        ∀ r ∈ Set.Iio (0 : ℝ),
          Integrable (fun x' => u (x', r)) volume ∧
            Integrable
              (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
                FourierSobolev.fourierHat (fun x' => u (x', r)) ξ)
              (FourierSobolev.dbarMeasureE E)
  · have hT_eq_on_H : ∀ y ∈ H, TangentialBesselOp.tanBesselL2 t δ m u y =
        FourierSobolev.fourierInvHat
          (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
            FourierSobolev.fourierHat (fun x' => u (x', y.2)) ξ) y.1 := by
      intro y hy
      have hy_neg : y.2 < 0 := by simpa [H, halfSpaceOpen_eq] using hy
      unfold TangentialBesselOp.tanBesselL2 TangentialBesselOp.tanBesselOnRegion
      simp only [hy_neg, ↓reduceIte]
      exact dite_eq_left_of_eq_true (eq_true h1)
    let u₀ : C87.ChartSpace n → ℂ := h1.1.mk uR
    have hu₀_sm : StronglyMeasurable u₀ := h1.1.stronglyMeasurable_mk
    have hu₀_ae : uR =ᵐ[volume] u₀ := h1.1.ae_eq_mk
    let K₁ : (ℝ × E) × E → ℂ := fun p =>
      Complex.exp (-Complex.I * ↑(inner ℝ p.2 p.1.2)) * u₀ (p.2, p.1.1)
    have hK₁_sm : StronglyMeasurable K₁ := by
      have h_exp : Continuous (fun p : (ℝ × E) × E => Complex.exp (-Complex.I * ↑(inner ℝ p.2 p.1.2))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_inner.comp ((continuous_snd).prodMk (continuous_snd.comp continuous_fst)))))
      have h_u₀ : StronglyMeasurable (fun p : (ℝ × E) × E => u₀ (p.2, p.1.1)) :=
        hu₀_sm.comp_measurable (continuous_snd.prodMk (continuous_fst.comp continuous_fst)).measurable
      exact h_exp.stronglyMeasurable.mul h_u₀
    let H₀ : ℝ × E → ℂ := fun q => ∫ z' : E, K₁ (q, z')
    have hH₀_sm : StronglyMeasurable H₀ := StronglyMeasurable.integral_prod_right hK₁_sm
    let K₂ : C87.ChartSpace n × E → ℂ := fun p =>
      Complex.exp (Complex.I * ↑(inner ℝ p.1.1 p.2)) *
        (TangentialBesselOp.tanRegSymbol t δ m p.2 * H₀ (p.1.2, p.2))
    have hK₂_sm : StronglyMeasurable K₂ := by
      have h_exp : Continuous (fun p : C87.ChartSpace n × E => Complex.exp (Complex.I * ↑(inner ℝ p.1.1 p.2))) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_inner.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))))
      have h_sym : Continuous (fun p : C87.ChartSpace n × E => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m p.2) :=
        (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol t hδ.le m).1.continuous.comp continuous_snd
      have h_H₀ : StronglyMeasurable (fun p : C87.ChartSpace n × E => H₀ (p.1.2, p.2)) :=
        hH₀_sm.comp_measurable ((continuous_snd.comp continuous_fst).prodMk continuous_snd).measurable
      exact h_exp.stronglyMeasurable.mul (h_sym.stronglyMeasurable.mul h_H₀)
    let T₀ : C87.ChartSpace n → ℂ := fun y =>
      ∫ ξ : E, K₂ (y, ξ) ∂(FourierSobolev.dbarMeasureE E)
    have hT₀_sm : StronglyMeasurable T₀ := StronglyMeasurable.integral_prod_right hK₂_sm
    have h_ae_slices : ∀ᵐ r : ℝ, (fun x' => u₀ (x', r)) =ᵐ[volume] (fun x' => uR (x', r)) := by
      rw [Measure.volume_eq_prod] at hu₀_ae
      have hswap : ∀ᵐ p : ℝ × E ∂((volume : Measure ℝ).prod (volume : Measure E)),
          u₀ (p.2, p.1) = uR (p.2, p.1) := by
        have hmp : MeasurePreserving (Prod.swap : ℝ × E → E × ℝ)
            ((volume : Measure ℝ).prod (volume : Measure E))
            ((volume : Measure E).prod (volume : Measure ℝ)) :=
          Measure.measurePreserving_swap
        exact hmp.quasiMeasurePreserving.ae (hu₀_ae.mono fun z hz => hz.symm)
      exact Measure.ae_ae_of_ae_prod hswap
    have hT₀_eq_ae : T₀ =ᵐ[volume.restrict H] TangentialBesselOp.tanBesselL2 t δ m u := by
      rw [volume_restrict_halfSpaceOpen]
      have h_r_good : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio (0 : ℝ))),
          r < 0 ∧ (fun x' => u₀ (x', r)) =ᵐ[volume] (fun x' => u (x', r)) := by
        have h1_neg : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio (0 : ℝ))), r < 0 :=
          ae_restrict_mem measurableSet_Iio
        have h2_ae : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio (0 : ℝ))),
            (fun x' => u₀ (x', r)) =ᵐ[volume] (fun x' => uR (x', r)) :=
          ae_restrict_of_ae h_ae_slices
        filter_upwards [h1_neg, h2_ae] with r hr hru
        refine ⟨hr, hru.trans (Filter.Eventually.of_forall fun z' => ?_)⟩
        simp [uR, hr]
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae h_r_good] with y hy
      rcases hy with ⟨hr, hru⟩
      have hy_H : y ∈ H := by simpa [H, halfSpaceOpen_eq] using hr
      rw [hT_eq_on_H y hy_H]
      dsimp [T₀, K₂, H₀, K₁, FourierSobolev.fourierInvHat]
      congr 1
      ext ξ
      congr 2
      exact integral_congr_ae (hru.mono fun z' hz' => by simp [hz'])
    have hT_aesm : AEStronglyMeasurable (TangentialBesselOp.tanBesselL2 t δ m u) (volume.restrict H) :=
      hT₀_sm.aestronglyMeasurable.congr hT₀_eq_ae
    let B₀ : ℝ := max 1 (δ ^ (-(t / 2)))
    have hB₀_nn : 0 ≤ B₀ := le_trans zero_le_one (le_max_left _ _)
    have hB₀ : ∀ ξ : E, ‖TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ξ‖ ≤ B₀ :=
      tanRegSymbol_norm_le t m hm hδ
    have hu_enorm_lt : ∫⁻ y in H, ‖u y‖ₑ ^ 2 ∂volume < ⊤ := memLp_to_lintegral_enorm_sq_lt_top hu
    have hu_aem : AEMeasurable (fun y : C87.ChartSpace n => ‖u y‖ₑ ^ 2)
        ((volume : Measure E).prod (volume.restrict (Set.Iio (0 : ℝ)))) := by
      rw [← volume_restrict_halfSpaceOpen]
      exact hu.aestronglyMeasurable.enorm.pow_const 2
    have hu_tonelli : ∫⁻ r : ℝ in Set.Iio (0 : ℝ), ∫⁻ x' : E, ‖u (x', r)‖ₑ ^ 2 ∂volume ∂volume =
        ∫⁻ y in H, ‖u y‖ₑ ^ 2 ∂volume := by
      rw [volume_restrict_halfSpaceOpen, ← lintegral_prod_symm _ hu_aem]
    have h_ae_slice_fin : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio (0 : ℝ))),
        ∫⁻ x' : E, ‖u (x', r)‖ₑ ^ 2 ∂volume < ⊤ := by
      refine ae_lt_top' (AEMeasurable.lintegral_prod_left' hu_aem) ?_
      rw [hu_tonelli]
      exact hu_enorm_lt.ne
    have h_ae_slice_bound : ∀ᵐ r : ℝ ∂(volume.restrict (Set.Iio (0 : ℝ))),
        ∫⁻ x' : E, ‖TangentialBesselOp.tanBesselL2 t δ m u (x', r)‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal (B₀ ^ 2) * ∫⁻ x' : E, ‖u (x', r)‖ₑ ^ 2 ∂volume := by
      filter_upwards [ae_restrict_mem measurableSet_Iio, h_ae_slice_fin] with r hr hr_fin
      rcases h1.2 r hr with ⟨hu_int, hhat_int⟩
      have hu_r_mem : MemLp (fun x' : E => u (x', r)) 2 (volume : Measure E) := by
        unfold MemLp
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hu_int.aestronglyMeasurable]
        simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hr_fin.ne
      have hhat_mem : MemLp (FourierSobolev.fourierHat (fun x' => u (x', r))) 2
          (FourierSobolev.dbarMeasureE E) :=
        FourierSobolev.memLp_two_fourierHat_of_integrable hu_int hu_r_mem
      let g_r : E → ℂ := fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
        FourierSobolev.fourierHat (fun x' => u (x', r)) ξ
      have hg_r_mem : MemLp g_r 2 (FourierSobolev.dbarMeasureE E) := by
        refine hhat_mem.of_le_mul (c := B₀) hhat_int.aestronglyMeasurable ?_
        filter_upwards with ξ
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hB₀ ξ) (norm_nonneg _)
      obtain ⟨_, hinv_eq⟩ := lintegral_enorm_sq_fourierInvHat_eq hhat_int hg_r_mem
      have hT_slice_eq : ∀ x' : E, TangentialBesselOp.tanBesselL2 t δ m u (x', r) =
          FourierSobolev.fourierInvHat g_r x' := fun x' =>
        hT_eq_on_H (x', r) (by simpa [H, halfSpaceOpen_eq] using hr)
      simp_rw [hT_slice_eq]
      rw [hinv_eq]
      have hpl_r := FourierSobolev.plancherel_norm_sq_of_integrable hu_int hu_r_mem
      have h_enorm_pl : ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => u (x', r)) ξ‖ₑ ^ 2
            ∂(FourierSobolev.dbarMeasureE E) =
          ∫⁻ x' : E, ‖u (x', r)‖ₑ ^ 2 ∂volume := by
        have hi1 : Integrable (fun x' : E => ‖u (x', r)‖ ^ 2) volume := hu_r_mem.norm.integrable_sq
        have hi2 : Integrable (fun ξ : E => ‖FourierSobolev.fourierHat (fun x' => u (x', r)) ξ‖ ^ 2)
            (FourierSobolev.dbarMeasureE E) := hhat_mem.norm.integrable_sq
        calc ∫⁻ ξ, ‖FourierSobolev.fourierHat (fun x' => u (x', r)) ξ‖ₑ ^ 2 ∂(FourierSobolev.dbarMeasureE E)
            = ∫⁻ ξ, ENNReal.ofReal (‖FourierSobolev.fourierHat (fun x' => u (x', r)) ξ‖ ^ 2)
                ∂(FourierSobolev.dbarMeasureE E) := by
              refine lintegral_congr fun ξ => ?_; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          _ = ENNReal.ofReal (∫ ξ, ‖FourierSobolev.fourierHat (fun x' => u (x', r)) ξ‖ ^ 2
                ∂(FourierSobolev.dbarMeasureE E)) :=
              (ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun _ => by positivity)).symm
          _ = ENNReal.ofReal (∫ x', ‖u (x', r)‖ ^ 2 ∂volume) := by rw [← hpl_r]
          _ = ∫⁻ x', ENNReal.ofReal (‖u (x', r)‖ ^ 2) ∂volume :=
              ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun _ => by positivity)
          _ = ∫⁻ x', ‖u (x', r)‖ₑ ^ 2 ∂volume := by
              refine lintegral_congr fun x' => ?_; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [← h_enorm_pl, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ => ?_
      dsimp [g_r]
      exact enorm_mul_sq_le_of_norm_le hB₀_nn (hB₀ ξ)
    have hT_enorm_aem : AEMeasurable (fun y : C87.ChartSpace n =>
        ‖TangentialBesselOp.tanBesselL2 t δ m u y‖ₑ ^ 2)
        ((volume : Measure E).prod (volume.restrict (Set.Iio (0 : ℝ)))) := by
      rw [← volume_restrict_halfSpaceOpen]
      exact hT_aesm.enorm.pow_const 2
    have hT_lt_top : ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m u y‖ₑ ^ 2 ∂volume < ⊤ := by
      calc ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m u y‖ₑ ^ 2 ∂volume
          = ∫⁻ r : ℝ in Set.Iio (0 : ℝ), ∫⁻ x' : E,
              ‖TangentialBesselOp.tanBesselL2 t δ m u (x', r)‖ₑ ^ 2 ∂volume ∂volume := by
            rw [volume_restrict_halfSpaceOpen, lintegral_prod_symm _ hT_enorm_aem]
        _ ≤ ∫⁻ r : ℝ in Set.Iio (0 : ℝ),
              ENNReal.ofReal (B₀ ^ 2) * ∫⁻ x' : E, ‖u (x', r)‖ₑ ^ 2 ∂volume ∂volume :=
            lintegral_mono_ae h_ae_slice_bound
        _ = ENNReal.ofReal (B₀ ^ 2) * ∫⁻ y in H, ‖u y‖ₑ ^ 2 ∂volume := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hu_tonelli]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu_enorm_lt
    unfold MemLp
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hT_aesm]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hT_lt_top.ne
  · have h_eq_global : Set.EqOn (TangentialBesselOp.tanBesselL2 t δ m u)
        (TangentialBesselOp.chartBesselL2Global t δ m uR) H := by
      intro y hy
      have hy_neg : y.2 < 0 := by simpa [H, halfSpaceOpen_eq] using hy
      unfold TangentialBesselOp.tanBesselL2 TangentialBesselOp.tanBesselOnRegion
      simp only [hy_neg, ↓reduceIte]
      exact dite_eq_right_of_eq_false (eq_false h1)
    have hglobal_mem : MemLp (TangentialBesselOp.chartBesselL2Global t δ m uR) 2
        (volume : Measure (C87.ChartSpace n)) := by
      unfold TangentialBesselOp.chartBesselL2Global
      dsimp only
      split_ifs with hg hm'
      · exact (Lp.memLp _).comp_measurePreserving
          (WithLp.volume_preserving_toLp (C87.TangentialSpace (2 * n - 1)) ℝ)
      · exact MemLp.zero
      · exact MemLp.zero
    have hglobal_H : MemLp (TangentialBesselOp.chartBesselL2Global t δ m uR) 2 (volume.restrict H) :=
      hglobal_mem.restrict H
    exact hglobal_H.ae_eq (ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n)
      fun y hy => (h_eq_global hy).symm)

private lemma hasTemperateGrowth_invTanRegSymbol {d : ℕ} (t : ℝ) (m : ℕ) {δ : ℝ} (_hδ : 0 ≤ δ) :
    Function.HasTemperateGrowth (fun ξ : C87.TangentialSpace d =>
      (((1 + ‖ξ‖ ^ 2) ^ (-(t - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ)) := by
  have hjb1 : Function.HasTemperateGrowth (fun ξ : C87.TangentialSpace d =>
      ((TangentialMultiplier.japaneseBracket' ξ ^ (-(t - 1)) : ℝ) : ℂ)) :=
    TangentialMultiplier.hasTemperateGrowth_japaneseBracket'_rpow (-(t - 1))
  have hjb2 : Function.HasTemperateGrowth (fun ξ : C87.TangentialSpace d =>
      ((TangentialMultiplier.japaneseBracket' ξ ^ (2 : ℝ) : ℝ) : ℂ)) :=
    TangentialMultiplier.hasTemperateGrowth_japaneseBracket'_rpow 2
  have hpoly : Function.HasTemperateGrowth (fun ξ : C87.TangentialSpace d =>
      ((1 : ℂ) + (δ : ℂ) * ((TangentialMultiplier.japaneseBracket' ξ ^ (2 : ℝ) : ℝ) : ℂ)) ^ m) :=
    ((Function.HasTemperateGrowth.const (1 : ℂ)).add
      ((Function.HasTemperateGrowth.const (δ : ℂ)).mul hjb2)).pow m
  have heq : (fun ξ : C87.TangentialSpace d =>
      (((1 + ‖ξ‖ ^ 2) ^ (-(t - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ)) =
      fun ξ => ((TangentialMultiplier.japaneseBracket' ξ ^ (-(t - 1)) : ℝ) : ℂ) *
        ((1 : ℂ) + (δ : ℂ) * ((TangentialMultiplier.japaneseBracket' ξ ^ (2 : ℝ) : ℝ) : ℂ)) ^ m := by
    ext ξ
    have hsq : TangentialMultiplier.japaneseBracket' ξ ^ (2 : ℝ) = 1 + ‖ξ‖ ^ 2 := by
      unfold TangentialMultiplier.japaneseBracket'
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      norm_num
    have hrpow : TangentialMultiplier.japaneseBracket' ξ ^ (-(t - 1)) =
        (1 + ‖ξ‖ ^ 2) ^ (-(t - 1) / 2) := by
      unfold TangentialMultiplier.japaneseBracket'
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hrpow, hsq, Real.rpow_natCast]
    push_cast
    rfl
  rw [heq]
  exact hjb1.mul hpoly

private lemma unitaryFourierMultFn_eq_fourierInvHat {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (m f : E → ℂ) (x : E) :
    TangentialMultiplier.unitaryFourierMultFn m f x =
      FourierSobolev.fourierInvHat (fun ξ => m ξ * FourierSobolev.fourierHat f ξ) x := by
  unfold TangentialMultiplier.unitaryFourierMultFn unitaryFourierInvIntegral
    unitaryFourierIntegral FourierSobolev.fourierInvHat FourierSobolev.fourierHat
  rw [dbarMeasureE_eq_smul, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  have hscale : (unitaryScale (Module.finrank ℝ E) : ℂ) *
      (unitaryScale (Module.finrank ℝ E) : ℂ) =
      (((2 * Real.pi)⁻¹ ^ Module.finrank ℝ E : ℝ) : ℂ) := by
    rw [← sq, ← Complex.ofReal_pow, unitaryScale_sq]
  simp only [Complex.real_smul]
  rw [← hscale, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  ring

private lemma tanBesselL2_schwartz_eq {n : ℕ} (t : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) (y : C87.ChartSpace n) :
    TangentialBesselOp.tanBesselL2 t δ m φ y =
      (TangentialMultiplier.tangentialMultCLM (TangentialBesselOp.tanRegSymbol t δ m) φ) y := by
  classical
  let E := C87.TangentialSpace (2 * n - 1)
  have hm_tg : Function.HasTemperateGrowth
      (TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m) :=
    TangentialBesselOp.hasTemperateGrowth_tanRegSymbol t hδ m
  have hφ_on_R : ∀ R : Set ℝ, MeasurableSet R →
      AEStronglyMeasurable (fun w : C87.ChartSpace n => if w.2 ∈ R then φ w else 0) volume ∧
        ∀ r ∈ R, Integrable (fun x' : E => φ (x', r)) volume ∧
          Integrable (fun ξ : E => TangentialBesselOp.tanRegSymbol t δ m ξ *
            FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ) (FourierSobolev.dbarMeasureE E) := by
    intro R hR
    refine ⟨?_, fun r _ => ?_⟩
    · have hind : (fun w : C87.ChartSpace n => if w.2 ∈ R then φ w else 0) =
          (Set.univ ×ˢ R).indicator (φ : C87.ChartSpace n → ℂ) := by
        ext w; by_cases hw : w.2 ∈ R <;> simp [hw]
      rw [hind]
      exact φ.continuous.aestronglyMeasurable.indicator (MeasurableSet.univ.prod hR)
    · let s : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r φ
      have hs_eq : (fun x' : E => φ (x', r)) = (s : E → ℂ) :=
        funext fun x' => (TangentialMultiplier.sliceSchwartzCLM_apply E r φ x').symm
      rw [hs_eq]
      refine ⟨s.integrable, ?_⟩
      have hresc : Function.HasTemperateGrowth
          (fun η : E => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ((2 * Real.pi) • η)) :=
        TangentialMultiplier.hasTemperateGrowth_rescale hm_tg
      let prod_sch : 𝓢(E, ℂ) := SchwartzMap.smulLeftCLM ℂ
        (fun η : E => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ((2 * Real.pi) • η)) (𝓕 s)
      have hint_vol : Integrable (fun ξ : E => (prod_sch : E → ℂ) ((2 * Real.pi)⁻¹ • ξ)) volume :=
        prod_sch.integrable.comp_smul (inv_ne_zero Real.two_pi_pos.ne')
      have hint_dbar : Integrable (fun ξ : E =>
          (prod_sch : E → ℂ) ((2 * Real.pi)⁻¹ • ξ)) (FourierSobolev.dbarMeasureE E) := by
        rw [dbarMeasureE_eq_smul, integrable_smul_measure
          (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top]
        exact hint_vol
      have heq_fn : (fun ξ : E => TangentialBesselOp.tanRegSymbol t δ m ξ *
          FourierSobolev.fourierHat (s : E → ℂ) ξ) =
          fun ξ : E => (prod_sch : E → ℂ) ((2 * Real.pi)⁻¹ • ξ) := by
        ext ξ
        dsimp [prod_sch]
        rw [SchwartzMap.smulLeftCLM_apply_apply hresc, smul_eq_mul,
          smul_inv_smul₀ Real.two_pi_pos.ne', FourierSobolev.fourierHat_eq_mathlib_fourier]
        rfl
      rw [heq_fn]
      exact hint_dbar
  have hinv_eq : TangentialBesselOp.tanBesselL2 t δ m φ y =
      FourierSobolev.fourierInvHat (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
        FourierSobolev.fourierHat (fun x' => φ (x', y.2)) ξ) y.1 := by
    by_cases hy : y.2 < 0
    · unfold TangentialBesselOp.tanBesselL2 TangentialBesselOp.tanBesselOnRegion
      simp only [hy, ↓reduceIte]
      exact dite_eq_left_of_eq_true (eq_true (hφ_on_R _ measurableSet_Iio))
    · unfold TangentialBesselOp.tanBesselL2 TangentialBesselOp.tanBesselOnRegion
      simp only [hy, ↓reduceIte]
      exact dite_eq_left_of_eq_true (eq_true (hφ_on_R _ measurableSet_Ici))
  rw [hinv_eq,
    TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn hm_tg φ y]
  exact (unitaryFourierMultFn_eq_fourierInvHat _ _ _).symm

private lemma fourierHat_slice_tangentialMultCLM {n : ℕ}
    {m : C87.TangentialSpace (2 * n - 1) → ℂ} (hm : Function.HasTemperateGrowth m)
    (φ : 𝓢(C87.ChartSpace n, ℂ)) (r : ℝ) (ξ : C87.TangentialSpace (2 * n - 1)) :
    FourierSobolev.fourierHat
        (fun x' => (TangentialMultiplier.tangentialMultCLM m φ) (x', r)) ξ =
      m ξ * FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ := by
  let E := C87.TangentialSpace (2 * n - 1)
  have hslice_fn : (fun x' : E => (TangentialMultiplier.tangentialMultCLM m φ) (x', r)) =
      (TangentialMultiplier.unitaryFourierMultCLM m (TangentialMultiplier.sliceSchwartzCLM E r φ) :
        E → ℂ) := by
    ext x'
    rw [← TangentialMultiplier.sliceSchwartzCLM_apply E r (TangentialMultiplier.tangentialMultCLM m φ),
      TangentialMultiplier.sliceSchwartzCLM_tangentialMultCLM hm φ r]
  rw [hslice_fn, FourierSobolev.fourierHat_eq_mathlib_fourier]
  change (𝓕 (SchwartzMap.fourierMultiplierCLM ℂ (fun η => m ((2 * Real.pi) • η))
      (TangentialMultiplier.sliceSchwartzCLM E r φ))) ((2 * Real.pi)⁻¹ • ξ) = _
  rw [SchwartzMap.fourierMultiplierCLM_apply, FourierInvPair.fourier_fourierInv_eq]
  have hresc : Function.HasTemperateGrowth (fun η : E => m ((2 * Real.pi) • η)) :=
    TangentialMultiplier.hasTemperateGrowth_rescale hm
  rw [SchwartzMap.smulLeftCLM_apply_apply hresc, smul_eq_mul,
    smul_inv_smul₀ Real.two_pi_pos.ne', SchwartzMap.fourier_coe,
    ← FourierSobolev.fourierHat_eq_mathlib_fourier]
  have hs : (TangentialMultiplier.sliceSchwartzCLM E r φ : E → ℂ) = fun x' => φ (x', r) :=
    funext fun x' => TangentialMultiplier.sliceSchwartzCLM_apply E r φ x'
  rw [hs]

private lemma integrable_fourier_exp_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f : E → ℂ} (hf : Integrable f volume) (ξ : E) :
    Integrable (fun x : E => Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * f x) volume := by
  refine hf.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)))).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · rw [norm_mul, show (-Complex.I * ↑(inner ℝ x ξ) : ℂ) = ↑(-inner ℝ x ξ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourierHat_sub {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {f g : E → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (ξ : E) :
    FourierSobolev.fourierHat (fun x => f x - g x) ξ =
      FourierSobolev.fourierHat f ξ - FourierSobolev.fourierHat g ξ := by
  unfold FourierSobolev.fourierHat
  have hsub : (fun x : E => Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * (f x - g x)) =
      (fun x => Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * f x) -
      (fun x => Complex.exp (-Complex.I * ↑(inner ℝ x ξ)) * g x) := by
    ext x; simp [mul_sub]
  rw [hsub]
  exact integral_sub (integrable_fourier_exp_mul hf ξ) (integrable_fourier_exp_mul hg ξ)

private lemma lintegral_enorm_sq_fourierHat_slice_eq {n : ℕ}
    (φ : 𝓢(C87.ChartSpace n, ℂ)) (r : ℝ) :
    ∫⁻ x' : C87.TangentialSpace (2 * n - 1), ‖φ (x', r)‖ₑ ^ 2 ∂volume =
      ∫⁻ ξ : C87.TangentialSpace (2 * n - 1),
        ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2
        ∂(FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let s : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r φ
  have hs_eq : (fun x' : E => φ (x', r)) = (s : E → ℂ) :=
    funext fun x' => (TangentialMultiplier.sliceSchwartzCLM_apply E r φ x').symm
  rw [hs_eq]
  have hs1 : Integrable (s : E → ℂ) volume := s.integrable
  have hs2 : MemLp (s : E → ℂ) 2 volume := s.memLp 2 volume
  have hhat2 : MemLp (FourierSobolev.fourierHat (s : E → ℂ)) 2 (FourierSobolev.dbarMeasureE E) :=
    FourierSobolev.memLp_two_fourierHat_of_integrable hs1 hs2
  have hpl := FourierSobolev.plancherel_norm_sq_of_integrable hs1 hs2
  have hi1 : Integrable (fun x' : E => ‖s x'‖ ^ 2) volume := hs2.norm.integrable_sq
  have hi2 : Integrable (fun ξ : E => ‖FourierSobolev.fourierHat (s : E → ℂ) ξ‖ ^ 2)
      (FourierSobolev.dbarMeasureE E) := hhat2.norm.integrable_sq
  calc ∫⁻ x' : E, ‖s x'‖ₑ ^ 2 ∂volume
      = ∫⁻ x' : E, ENNReal.ofReal (‖s x'‖ ^ 2) ∂volume := by
        refine lintegral_congr fun x' => ?_; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = ENNReal.ofReal (∫ x' : E, ‖s x'‖ ^ 2 ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hi1 (Filter.Eventually.of_forall fun _ => by positivity)).symm
    _ = ENNReal.ofReal (∫ ξ : E, ‖FourierSobolev.fourierHat (s : E → ℂ) ξ‖ ^ 2
          ∂(FourierSobolev.dbarMeasureE E)) := by rw [hpl]
    _ = ∫⁻ ξ : E, ENNReal.ofReal (‖FourierSobolev.fourierHat (s : E → ℂ) ξ‖ ^ 2)
          ∂(FourierSobolev.dbarMeasureE E) :=
        ofReal_integral_eq_lintegral_ofReal hi2 (Filter.Eventually.of_forall fun _ => by positivity)
    _ = ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (s : E → ℂ) ξ‖ₑ ^ 2
          ∂(FourierSobolev.dbarMeasureE E) := by
        refine lintegral_congr fun ξ => ?_; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma lintegral_enorm_sq_chart_eq_slices {n : ℕ} (φ : 𝓢(C87.ChartSpace n, ℂ)) :
    ∫⁻ y : C87.ChartSpace n, ‖φ y‖ₑ ^ 2 ∂volume =
      ∫⁻ r : ℝ, ∫⁻ ξ : C87.TangentialSpace (2 * n - 1),
        ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2
        ∂(FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1))) ∂volume := by
  have hae : AEMeasurable (fun y : C87.ChartSpace n => ‖φ y‖ₑ ^ 2)
      ((volume : Measure (C87.TangentialSpace (2 * n - 1))).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact φ.continuous.measurable.enorm.pow_const 2 |>.aemeasurable
  rw [Measure.volume_eq_prod, lintegral_prod_symm _ hae]
  refine lintegral_congr fun r => lintegral_enorm_sq_fourierHat_slice_eq φ r

private lemma lintegral_enorm_sq_le_of_schwartz_duality {n : ℕ}
    {G : C87.ChartSpace n → ℂ}
    (hG : MemLp G 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    {B : ℝ} (_hB_nn : 0 ≤ B)
    (hduality : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ‖∫ y in C83.W9.HalfSpaceOpen n, G y * starRingEnd ℂ (φ y)‖ ≤
        B * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2)) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖G y‖ₑ ^ 2 ∂volume ≤ ENNReal.ofReal (B ^ 2) := by
  let H := C83.W9.HalfSpaceOpen n
  let G_ind : C87.ChartSpace n → ℂ := H.indicator G
  have hG_ind : MemLp G_ind 2 (volume : Measure (C87.ChartSpace n)) :=
    (memLp_indicator_iff_restrict (measurableSet_halfSpaceOpen n)).mpr hG
  let G_lp_fn : ChartSobolev.ChartLp2 n → ℂ := fun p => G_ind p.ofLp
  have hG_lp : MemLp G_lp_fn 2 (volume : Measure (ChartSobolev.ChartLp2 n)) :=
    hG_ind.comp_measurePreserving (WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ)
  let w : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n)) := hG_lp.toLp G_lp_fn
  let S_closed : Set (Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n))) :=
    {v | ‖inner ℂ v w‖ ≤ B * ‖v‖}
  have hS_closed : IsClosed S_closed :=
    isClosed_le (Continuous.norm (continuous_id.inner continuous_const))
      (continuous_const.mul continuous_norm)
  have h_on_schwartz : ∀ ψ : 𝓢(ChartSobolev.ChartLp2 n, ℂ),
      SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure (ChartSobolev.ChartLp2 n)) ψ ∈ S_closed := by
    intro ψ
    dsimp [S_closed]
    let φ : 𝓢(C87.ChartSpace n, ℂ) :=
      (TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))).symm ψ
    have hψ_eq : ∀ p : ChartSobolev.ChartLp2 n, ψ p = φ p.ofLp := fun p => by
      have hinv := congrArg (fun f : 𝓢(ChartSobolev.ChartLp2 n, ℂ) => f p)
        ((TangentialMultiplier.toLp2Schwartz (C87.TangentialSpace (2 * n - 1))).apply_symm_apply ψ)
      rw [← hinv]
      exact TangentialMultiplier.toLp2Schwartz_apply _ φ p
    have hinner_eq : inner ℂ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
        (volume : Measure (ChartSobolev.ChartLp2 n)) ψ) w =
        ∫ y in H, G y * starRingEnd ℂ (φ y) := by
      rw [L2.inner_def]
      have hae1 : ((SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
          (volume : Measure (ChartSobolev.ChartLp2 n)) ψ : ChartSobolev.ChartLp2 n → ℂ)) =ᵐ[volume]
          fun p => φ p.ofLp := by
        rw [SchwartzMap.toLpCLM_apply]
        exact (ψ.coeFn_toLp 2 volume).trans (Filter.Eventually.of_forall hψ_eq)
      have hae2 : (w : ChartSobolev.ChartLp2 n → ℂ) =ᵐ[volume] G_lp_fn := hG_lp.coeFn_toLp
      have hcongr : (∫ p : ChartSobolev.ChartLp2 n,
          inner ℂ ((SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
            (volume : Measure (ChartSobolev.ChartLp2 n)) ψ : ChartSobolev.ChartLp2 n → ℂ) p) (w p)) =
          ∫ p : ChartSobolev.ChartLp2 n, G_ind p.ofLp * starRingEnd ℂ (φ p.ofLp) := by
        refine integral_congr_ae ?_
        filter_upwards [hae1, hae2] with p hp1 hp2
        rw [hp1, hp2, RCLike.inner_apply]
      rw [hcongr]
      have hofLp_emb : MeasurableEmbedding (WithLp.ofLp : ChartSobolev.ChartLp2 n → C87.ChartSpace n) :=
        (TangentialMultiplier.prodToLp2CLE (C87.TangentialSpace (2 * n - 1))).symm.toHomeomorph.measurableEmbedding
      rw [(WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ).integral_comp hofLp_emb
        (fun y : C87.ChartSpace n => G_ind y * starRingEnd ℂ (φ y))]
      have hind_eq : (fun y : C87.ChartSpace n => G_ind y * starRingEnd ℂ (φ y)) =
          H.indicator (fun y => G y * starRingEnd ℂ (φ y)) := by
        ext y; by_cases hy : y ∈ H <;> simp [G_ind, hy]
      rw [hind_eq, integral_indicator (measurableSet_halfSpaceOpen n)]
    have hnorm_eq : ‖SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
        (volume : Measure (ChartSobolev.ChartLp2 n)) ψ‖ =
        Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
      have hsq : ENNReal.ofReal (‖SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
          (volume : Measure (ChartSobolev.ChartLp2 n)) ψ‖ ^ 2) =
          ENNReal.ofReal (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
        rw [SchwartzMap.toLpCLM_apply]
        have hmem_lp : MemLp (ψ : ChartSobolev.ChartLp2 n → ℂ) 2 volume := ψ.memLp 2 volume
        have htoLp_eq : ψ.toLp 2 volume = hmem_lp.toLp ψ := rfl
        rw [htoLp_eq, memLp_sq_norm_toLp hmem_lp]
        have hofLp_emb : MeasurableEmbedding (WithLp.ofLp : ChartSobolev.ChartLp2 n → C87.ChartSpace n) :=
          (TangentialMultiplier.prodToLp2CLE (C87.TangentialSpace (2 * n - 1))).symm.toHomeomorph.measurableEmbedding
        have h_lint : (∫⁻ p : ChartSobolev.ChartLp2 n, ‖ψ p‖ₑ ^ 2 ∂volume) =
            ∫⁻ y : C87.ChartSpace n, ‖φ y‖ₑ ^ 2 ∂volume := by
          have hpsi_fn : (fun p : ChartSobolev.ChartLp2 n => ‖ψ p‖ₑ ^ 2) =
              fun p => ‖φ p.ofLp‖ₑ ^ 2 := funext fun p => by rw [hψ_eq p]
          rw [hpsi_fn]
          exact (WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ).lintegral_comp_emb
            hofLp_emb (fun y : C87.ChartSpace n => ‖φ y‖ₑ ^ 2)
        rw [h_lint]
        have hφ_mem := schwartz_chart_memLp φ
        have hi : Integrable (fun y : C87.ChartSpace n => ‖φ y‖ ^ 2) volume :=
          hφ_mem.norm.integrable_sq
        rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity)]
        refine lintegral_congr fun y => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hsq_real : ‖SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
          (volume : Measure (ChartSobolev.ChartLp2 n)) ψ‖ ^ 2 =
          ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2 :=
        (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)).mp hsq
      rw [← hsq_real, Real.sqrt_sq (norm_nonneg _)]
    change ‖inner ℂ (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
        (volume : Measure (ChartSobolev.ChartLp2 n)) ψ) w‖ ≤
      B * ‖SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞) (volume : Measure (ChartSobolev.ChartLp2 n)) ψ‖
    rw [hinner_eq, hnorm_eq]
    exact hduality φ
  have hdense : DenseRange (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
      (volume : Measure (ChartSobolev.ChartLp2 n))) :=
    SchwartzMap.denseRange_toLpCLM (by norm_num)
  have hall : ∀ v : Lp ℂ 2 (volume : Measure (ChartSobolev.ChartLp2 n)), v ∈ S_closed := by
    intro v
    have hsub : Set.range (SchwartzMap.toLpCLM ℝ ℂ (2 : ℝ≥0∞)
        (volume : Measure (ChartSobolev.ChartLp2 n))) ⊆ S_closed := by
      rintro _ ⟨ψ, rfl⟩
      exact h_on_schwartz ψ
    have hcl := closure_minimal hsub hS_closed
    rw [hdense.closure_range] at hcl
    exact hcl (Set.mem_univ v)
  have hw_in : ‖inner ℂ w w‖ ≤ B * ‖w‖ := hall w
  have hw_self : ‖inner ℂ w w‖ = ‖w‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  rw [hw_self] at hw_in
  have hw_sq_le : ‖w‖ ^ 2 ≤ B ^ 2 := by
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0]; norm_num; exact sq_nonneg B
    · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hw_le : ‖w‖ ≤ B := le_of_mul_le_mul_right (by linarith : ‖w‖ * ‖w‖ ≤ B * ‖w‖) hw_pos
      exact pow_le_pow_left₀ (norm_nonneg _) hw_le 2
  have h_lint_w : (∫⁻ y in H, ‖G y‖ₑ ^ 2 ∂volume) = ENNReal.ofReal (‖w‖ ^ 2) := by
    rw [memLp_sq_norm_toLp hG_lp]
    have hofLp_emb : MeasurableEmbedding (WithLp.ofLp : ChartSobolev.ChartLp2 n → C87.ChartSpace n) :=
      (TangentialMultiplier.prodToLp2CLE (C87.TangentialSpace (2 * n - 1))).symm.toHomeomorph.measurableEmbedding
    have h_ofLp : (∫⁻ p : ChartSobolev.ChartLp2 n, ‖G_lp_fn p‖ₑ ^ 2 ∂volume) =
        ∫⁻ y : C87.ChartSpace n, ‖G_ind y‖ₑ ^ 2 ∂volume :=
      (WithLp.volume_preserving_ofLp (C87.TangentialSpace (2 * n - 1)) ℝ).lintegral_comp_emb
        hofLp_emb (fun y : C87.ChartSpace n => ‖G_ind y‖ₑ ^ 2)
    rw [h_ofLp]
    have hind_en : (fun y : C87.ChartSpace n => ‖G_ind y‖ₑ ^ 2) =
        H.indicator (fun y => ‖G y‖ₑ ^ 2) := by
      ext y; by_cases hy : y ∈ H <;> simp [G_ind, hy]
    rw [hind_en, lintegral_indicator (measurableSet_halfSpaceOpen n)]
  rw [h_lint_w]
  exact ENNReal.ofReal_le_ofReal hw_sq_le

private lemma lintegral_tanBesselL2_le_of_le {n : ℕ} {s t : ℝ} (hst : s ≤ t) (m : ℕ)
    (hm : t ≤ (2 * m : ℝ)) {δ : ℝ} (hδ : 0 < δ) {u : C87.ChartSpace n → ℂ}
    (hu : MemLp u 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 s δ m u y‖ₑ ^ 2 ≤
      ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m u y‖ₑ ^ 2 := by
  let E := C87.TangentialSpace (2 * n - 1)
  let H := C83.W9.HalfSpaceOpen n
  have hs_m : s ≤ (2 * m : ℝ) := hst.trans hm
  let Ts_u := TangentialBesselOp.tanBesselL2 s δ m u
  let Tt_u := TangentialBesselOp.tanBesselL2 t δ m u
  have hTs_mem : MemLp Ts_u 2 (volume.restrict H) := tanBesselL2_memLp_halfSpace s m hs_m hδ hu
  have hTt_mem : MemLp Tt_u 2 (volume.restrict H) := tanBesselL2_memLp_halfSpace t m hm hδ hu
  let U_lp : Lp ℂ 2 (volume.restrict H) := hTt_mem.toLp Tt_u
  have hU_sq : ENNReal.ofReal (‖U_lp‖ ^ 2) = ∫⁻ y in H, ‖Tt_u y‖ₑ ^ 2 ∂volume :=
    memLp_sq_norm_toLp hTt_mem
  have h_duality : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ‖∫ y in H, Ts_u y * starRingEnd ℂ (φ y)‖ ≤
        ‖U_lp‖ * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
    intro φ
    let q_sym : E → ℂ := fun ξ => ((TangentialMultiplier.japaneseBracket' ξ ^ (s - t) : ℝ) : ℂ)
    have hq_tg : Function.HasTemperateGrowth q_sym :=
      TangentialMultiplier.hasTemperateGrowth_japaneseBracket'_rpow (s - t)
    let σ_s := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) s δ m
    let σ_t := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m
    have hσs_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) s hδ.le m
    have hσt_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le m
    let B_φ : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM q_sym φ
    have h_sym_prod : σ_t * q_sym = σ_s := by
      ext ξ
      dsimp [σ_t, σ_s, q_sym]
      rw [tanRegSymbol_eq_ofReal, tanRegSymbol_eq_ofReal]
      have hjb : TangentialMultiplier.japaneseBracket' ξ ^ (s - t) =
          (1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) := by
        unfold TangentialMultiplier.japaneseBracket'
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [hjb]
      unfold tanRegReal
      have hadd : (1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) =
          (1 + ‖ξ‖ ^ 2) ^ (s / 2) := by
        rw [← Real.rpow_add (by positivity)]
        congr 1; ring
      push_cast
      calc (((1 + ‖ξ‖ ^ 2) ^ (t / 2) : ℝ) : ℂ) * (((1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) *
            (((1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ)
          = ((((1 + ‖ξ‖ ^ 2) ^ (t / 2) * (1 + ‖ξ‖ ^ 2) ^ ((s - t) / 2) : ℝ) : ℂ)) *
              (((1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by push_cast; ring
        _ = (((1 + ‖ξ‖ ^ 2) ^ (s / 2) : ℝ) : ℂ) *
              (((1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ) := by rw [hadd]
    have hT_B : ∀ y : C87.ChartSpace n,
        TangentialBesselOp.tanBesselL2 t δ m B_φ y = TangentialBesselOp.tanBesselL2 s δ m φ y := by
      intro y
      rw [tanBesselL2_schwartz_eq t hδ.le m B_φ y, tanBesselL2_schwartz_eq s hδ.le m φ y]
      dsimp [B_φ]
      rw [TangentialMultiplier.tangentialMultCLM_comp hσt_tg hq_tg φ, h_sym_prod]
    have hφ_H : MemLp (φ : C87.ChartSpace n → ℂ) 2 (volume.restrict H) :=
      (schwartz_chart_memLp φ).restrict H
    have hB_H : MemLp (B_φ : C87.ChartSpace n → ℂ) 2 (volume.restrict H) :=
      (schwartz_chart_memLp B_φ).restrict H
    have h_eq1 : (∫ y in H, Ts_u y * starRingEnd ℂ (φ y)) =
        ∫ y in H, u y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 s δ m φ y) :=
      TangentialBesselOp.tanBesselL2_symm_halfSpace s m hs_m hδ hu hφ_H
    have h_eq2 : (∫ y in H, u y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m B_φ y)) =
        ∫ y in H, Tt_u y * starRingEnd ℂ (B_φ y) :=
      (TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hu hB_H).symm
    have h_eq_all : (∫ y in H, Ts_u y * starRingEnd ℂ (φ y)) =
        ∫ y in H, Tt_u y * starRingEnd ℂ (B_φ y) := by
      rw [h_eq1]
      have hfun : (fun y => u y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 s δ m φ y)) =
          fun y => u y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m B_φ y) := by
        ext y; rw [hT_B y]
      rw [hfun, h_eq2]
    let B_lp : Lp ℂ 2 (volume.restrict H) := hB_H.toLp (B_φ : C87.ChartSpace n → ℂ)
    have h_inner_eq : (∫ y in H, Tt_u y * starRingEnd ℂ (B_φ y)) = inner ℂ B_lp U_lp := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hB_H.coeFn_toLp, hTt_mem.coeFn_toLp] with y hyB hyU
      rw [hyB, hyU, RCLike.inner_apply]
    have hcs : ‖∫ y in H, Ts_u y * starRingEnd ℂ (φ y)‖ ≤ ‖B_lp‖ * ‖U_lp‖ := by
      rw [h_eq_all, h_inner_eq]
      exact norm_inner_le_norm B_lp U_lp
    have hB_le_φ : ‖B_lp‖ ≤ Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
      have h_slice_le : ∫⁻ y : C87.ChartSpace n, ‖B_φ y‖ₑ ^ 2 ∂volume ≤
          ∫⁻ y : C87.ChartSpace n, ‖φ y‖ₑ ^ 2 ∂volume := by
        rw [lintegral_enorm_sq_chart_eq_slices B_φ, lintegral_enorm_sq_chart_eq_slices φ]
        refine lintegral_mono fun r => lintegral_mono fun ξ => ?_
        dsimp [B_φ]
        rw [fourierHat_slice_tangentialMultCLM hq_tg φ r ξ, enorm_mul, mul_pow]
        have hq_le : ‖q_sym ξ‖ ≤ 1 := by
          dsimp [q_sym]
          rw [Complex.norm_real, Real.norm_of_nonneg
            (Real.rpow_nonneg (TangentialMultiplier.japaneseBracket'_pos ξ).le _)]
          exact Real.rpow_le_one_of_one_le_of_nonpos
            (TangentialMultiplier.one_le_japaneseBracket' ξ) (sub_nonpos.mpr hst)
        have hq_en : ‖q_sym ξ‖ₑ ^ 2 ≤ 1 := by
          have : ‖q_sym ξ‖ₑ ≤ 1 := by
            rw [← ofReal_norm, ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hq_le
          simpa using pow_le_pow_left' this 2
        simpa using mul_le_mul_of_nonneg_right hq_en zero_le
      have h_en_le : ENNReal.ofReal (‖B_lp‖ ^ 2) ≤ ENNReal.ofReal (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
        rw [memLp_sq_norm_toLp hB_H]
        refine (setLIntegral_le_lintegral H (fun y => ‖B_φ y‖ₑ ^ 2)).trans (h_slice_le.trans_eq ?_)
        have hi := (schwartz_chart_memLp φ).norm.integrable_sq
        rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity)]
        refine lintegral_congr fun y => ?_; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hsq : ‖B_lp‖ ^ 2 ≤ ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp h_en_le
      rw [← Real.sqrt_sq (norm_nonneg B_lp)]
      exact Real.sqrt_le_sqrt hsq
    calc ‖∫ y in H, Ts_u y * starRingEnd ℂ (φ y)‖
        ≤ ‖B_lp‖ * ‖U_lp‖ := hcs
      _ ≤ Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) * ‖U_lp‖ :=
          mul_le_mul_of_nonneg_right hB_le_φ (norm_nonneg _)
      _ = ‖U_lp‖ * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := mul_comm _ _
  calc ∫⁻ y in H, ‖Ts_u y‖ₑ ^ 2 ∂volume
      ≤ ENNReal.ofReal (‖U_lp‖ ^ 2) := lintegral_enorm_sq_le_of_schwartz_duality hTs_mem (norm_nonneg _) h_duality
    _ = ∫⁻ y in H, ‖Tt_u y‖ₑ ^ 2 ∂volume := hU_sq

end GlobalCommutator

private lemma fourierHat_slice_tangentialMult_comm {n : ℕ}
    {σ : C87.TangentialSpace (2 * n - 1) → ℂ} (hσ : Function.HasTemperateGrowth σ)
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (ψ : 𝓢(C87.ChartSpace n, ℂ)) (r : ℝ) (ξ : C87.TangentialSpace (2 * n - 1)) :
    FourierSobolev.fourierHat
      (fun x' =>
        (TangentialMultiplier.tangentialMultCLM σ (TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs ψ) -
          TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs (TangentialMultiplier.tangentialMultCLM σ ψ))
          (x', r)) ξ =
      ∫ ζ : C87.TangentialSpace (2 * n - 1),
        (σ ξ - σ ζ) *
          FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
          FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ
        ∂FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1)) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let μ := FourierSobolev.dbarMeasureE E
  obtain ⟨hs_r, hcs_r⟩ := slice_contDiff_hasCompactSupport ha_cd ha_cs r
  let a_r_sch : 𝓢(E, ℂ) := TangentialMultiplier.ccInfToSchwartz hs_r hcs_r
  have ha_r_pt : ∀ x' : E, a_r_sch x' = a (x', r) := fun x' =>
    TangentialMultiplier.ccInfToSchwartz_apply hs_r hcs_r x'
  have ha_r_eq : (a_r_sch : E → ℂ) = fun x' => a (x', r) := funext ha_r_pt
  let aψ_sch : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs ψ
  let Tψ_sch : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM σ ψ
  let sψ : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r ψ
  let sTψ : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r Tψ_sch
  have hsψ_eq : (sψ : E → ℂ) = fun x' => ψ (x', r) :=
    funext fun x' => TangentialMultiplier.sliceSchwartzCLM_apply E r ψ x'
  have hsTψ_eq : (sTψ : E → ℂ) = fun x' => Tψ_sch (x', r) :=
    funext fun x' => TangentialMultiplier.sliceSchwartzCLM_apply E r Tψ_sch x'
  have hdiff_eq : (fun x' : E =>
      (TangentialMultiplier.tangentialMultCLM σ aψ_sch -
        TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs Tψ_sch) (x', r)) =
      fun x' => (TangentialMultiplier.tangentialMultCLM σ aψ_sch) (x', r) - a_r_sch x' * sTψ x' := by
    ext x'
    rw [sub_apply, TangentialMultiplier.ccInfMulSchwartz_apply, ha_r_pt x', hsTψ_eq]
  have h_int1 : Integrable (fun x' : E =>
      (TangentialMultiplier.tangentialMultCLM σ aψ_sch) (x', r)) volume :=
    (TangentialMultiplier.sliceSchwartzCLM E r (TangentialMultiplier.tangentialMultCLM σ aψ_sch)).integrable
  have h_int2 : Integrable (fun x' : E => a_r_sch x' * sTψ x') volume := by
    have heq : (fun x' : E => a_r_sch x' * sTψ x') =
        (TangentialMultiplier.ccInfMulSchwartz hs_r hcs_r sTψ : E → ℂ) := by
      ext x'; rw [TangentialMultiplier.ccInfMulSchwartz_apply, ha_r_pt x']
    rw [heq]
    exact (TangentialMultiplier.ccInfMulSchwartz hs_r hcs_r sTψ).integrable
  change FourierSobolev.fourierHat (fun x' =>
      (TangentialMultiplier.tangentialMultCLM σ aψ_sch -
        TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs Tψ_sch) (x', r)) ξ = _
  rw [hdiff_eq, fourierHat_sub h_int1 h_int2 ξ]
  have hterm1 : FourierSobolev.fourierHat (fun x' =>
      (TangentialMultiplier.tangentialMultCLM σ aψ_sch) (x', r)) ξ =
      σ ξ * ∫ ζ : E, FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
        FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ ∂μ := by
    rw [fourierHat_slice_tangentialMultCLM hσ aψ_sch r ξ]
    congr 1
    have haψ_r : (fun x' : E => aψ_sch (x', r)) = fun x' => a_r_sch x' * sψ x' := by
      ext x'; rw [TangentialMultiplier.ccInfMulSchwartz_apply, ha_r_pt x', hsψ_eq]
    rw [haψ_r, FourierSobolev.fourierHat_mul_eq_convIntegral_of_integrable a_r_sch sψ.integrable ξ]
    simp only [ha_r_eq, hsψ_eq]
    rfl
  have hterm2 : FourierSobolev.fourierHat (fun x' => a_r_sch x' * sTψ x') ξ =
      ∫ ζ : E, FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
        (σ ζ * FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ) ∂μ := by
    rw [FourierSobolev.fourierHat_mul_eq_convIntegral_of_integrable a_r_sch sTψ.integrable ξ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [ha_r_eq, hsTψ_eq]
    dsimp [Tψ_sch]
    rw [fourierHat_slice_tangentialMultCLM hσ ψ r ζ]
  obtain ⟨Ma_hat, hMa_hat⟩ : ∃ Ma_hat : ℝ, ∀ η : E,
      ‖FourierSobolev.fourierHat (fun x' => a (x', r)) η‖ ≤ Ma_hat :=
    ⟨∫ x' : E, ‖a_r_sch x'‖, fun η => by rw [← ha_r_eq]; exact FourierSobolev.norm_fourierHat_le _ η⟩
  have hψ_hat_int : Integrable (fun ζ : E =>
      FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ) μ := by
    rw [← hsψ_eq]
    exact FourierSobolev.integrable_fourierHat_of_schwartz sψ
  have hTψ_hat_int : Integrable (fun ζ : E =>
      σ ζ * FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ) μ := by
    have hint := FourierSobolev.integrable_fourierHat_of_schwartz sTψ
    rw [hsTψ_eq] at hint
    have h_fn : FourierSobolev.fourierHat (fun x' => Tψ_sch (x', r)) =
        fun ζ => σ ζ * FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ :=
      funext fun ζ => by dsimp [Tψ_sch]; exact fourierHat_slice_tangentialMultCLM hσ ψ r ζ
    rwa [h_fn] at hint
  have hint_conv1 : Integrable (fun ζ : E => σ ξ *
      (FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
        FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ)) μ := by
    refine (hψ_hat_int.norm.const_mul (‖σ ξ‖ * Ma_hat)).mono' ?_ (Filter.Eventually.of_forall fun ζ => ?_)
    · rw [← ha_r_eq, ← hsψ_eq]
      exact (continuous_const.mul ((FourierSobolev.continuous_fourierHat a_r_sch.integrable).comp
        (continuous_const.sub continuous_id) |>.mul
        (FourierSobolev.continuous_fourierHat sψ.integrable))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMa_hat _) (norm_nonneg _)) (norm_nonneg _)
  have hint_conv2 : Integrable (fun ζ : E =>
      FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
        (σ ζ * FourierSobolev.fourierHat (fun x' => ψ (x', r)) ζ)) μ := by
    refine (hTψ_hat_int.norm.const_mul Ma_hat).mono' ?_ (Filter.Eventually.of_forall fun ζ => ?_)
    · rw [← ha_r_eq, ← hsψ_eq]
      exact (((FourierSobolev.continuous_fourierHat a_r_sch.integrable).comp
        (continuous_const.sub continuous_id)).mul
        (hσ.1.continuous.mul (FourierSobolev.continuous_fourierHat sψ.integrable))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hMa_hat _) (norm_nonneg _)
  rw [hterm1, hterm2, ← integral_const_mul, ← integral_sub hint_conv1 hint_conv2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  ring

theorem tanBessel_global_commutator_bound {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ u : C87.ChartSpace n → ℂ,
        MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖a y * TangentialBesselOp.tanBesselL2 t δ m u y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y‖ₑ ^ 2 ≤
          ENNReal.ofReal C *
            ((∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m u y‖ₑ ^ 2) +
             (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖u y‖ₑ ^ 2)) := by
  let E := C87.TangentialSpace (2 * n - 1)
  let H := C83.W9.HalfSpaceOpen n
  let a_conj : C87.ChartSpace n → ℂ := fun y => starRingEnd ℂ (a y)
  have hconj_cd : ContDiff ℝ ∞ a_conj := Complex.conjCLE.contDiff.comp ha_cd
  have hconj_cs : HasCompactSupport a_conj := ha_cs.comp_left (map_zero (starRingEnd ℂ))
  obtain ⟨Ma, hMa_nn, hMa⟩ := hasCompactSupport_bounded ha_cd.continuous ha_cs
  let K_sym : ℝ := |t| + 2 * (m : ℝ)
  let p_exp : ℝ := |t - 1| / 2 + (m : ℝ)
  let M_exp : ℝ := |t - 1| + 2 * (m : ℝ) + 1
  obtain ⟨Ca, hCa_nn, hCa⟩ := uniform_weighted_fourierHat_L1_bound hconj_cd hconj_cs M_exp
  let C : ℝ := (K_sym * (2 : ℝ) ^ p_exp * Ca) ^ 2
  have hC_nn : 0 ≤ C := sq_nonneg _
  refine ⟨C, hC_nn, fun {δ} hδ u hu => ?_⟩
  let G : C87.ChartSpace n → ℂ := fun y =>
    a y * TangentialBesselOp.tanBesselL2 t δ m u y -
      TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y
  have hau_mem : MemLp (fun z : C87.ChartSpace n => a z * u z) 2 (volume.restrict H) := by
    refine hu.of_le_mul (c := Ma)
      (ha_cd.continuous.aestronglyMeasurable.restrict.mul hu.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
  have hTu_mem : MemLp (TangentialBesselOp.tanBesselL2 t δ m u) 2 (volume.restrict H) :=
    tanBesselL2_memLp_halfSpace t m hm hδ hu
  have hTau_mem : MemLp (TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z)) 2 (volume.restrict H) :=
    tanBesselL2_memLp_halfSpace t m hm hδ hau_mem
  have haTu_mem : MemLp (fun y : C87.ChartSpace n => a y * TangentialBesselOp.tanBesselL2 t δ m u y) 2
      (volume.restrict H) := by
    refine hTu_mem.of_le_mul (c := Ma)
      (ha_cd.continuous.aestronglyMeasurable.restrict.mul hTu_mem.aestronglyMeasurable) ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
  have hG_mem : MemLp G 2 (volume.restrict H) := haTu_mem.sub hTau_mem
  have hm1 : t - 1 ≤ (2 * m : ℝ) := by linarith
  have hTm1u_mem : MemLp (TangentialBesselOp.tanBesselL2 (t - 1) δ m u) 2 (volume.restrict H) :=
    tanBesselL2_memLp_halfSpace (t - 1) m hm1 hδ hu
  let U_lp : Lp ℂ 2 (volume.restrict H) := hTm1u_mem.toLp _
  have hU_sq : ENNReal.ofReal (‖U_lp‖ ^ 2) =
      ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m u y‖ₑ ^ 2 ∂volume :=
    memLp_sq_norm_toLp hTm1u_mem
  let B_const : ℝ := K_sym * (2 : ℝ) ^ p_exp * Ca * ‖U_lp‖
  have hB_nn : 0 ≤ B_const := mul_nonneg (mul_nonneg (mul_nonneg (by dsimp [K_sym]; positivity) (by positivity)) hCa_nn) (norm_nonneg _)
  have h_duality : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ‖∫ y in H, G y * starRingEnd ℂ (φ y)‖ ≤
        B_const * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
    intro φ
    let σ_t := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m
    let σ_tm1 := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) (t - 1) δ m
    let invSym : E → ℂ := fun ξ =>
      (((1 + ‖ξ‖ ^ 2) ^ (-(t - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ)
    have hσt_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le m
    have hσtm1_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) (t - 1) hδ.le m
    have hinv_tg := hasTemperateGrowth_invTanRegSymbol (d := 2 * n - 1) t m hδ.le
    let aφ_sch : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.ccInfMulSchwartz hconj_cd hconj_cs φ
    let Ttφ_sch : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM σ_t φ
    let S_φ : 𝓢(C87.ChartSpace n, ℂ) :=
      TangentialMultiplier.tangentialMultCLM σ_t aφ_sch -
        TangentialMultiplier.ccInfMulSchwartz hconj_cd hconj_cs Ttφ_sch
    let B_φ : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM invSym S_φ
    have h_sym_id : σ_tm1 * invSym = 1 := by
      ext ξ
      dsimp [σ_tm1, invSym]
      rw [tanRegSymbol_eq_ofReal]
      unfold tanRegReal
      have hq1 : (1 + ‖ξ‖ ^ 2 : ℝ) ^ ((t - 1) / 2) * (1 + ‖ξ‖ ^ 2 : ℝ) ^ (-(t - 1) / 2) = 1 := by
        rw [← Real.rpow_add (by positivity)]
        convert Real.rpow_zero _; ring
      have hq2 : (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) = 1 := by
        rw [← Real.rpow_add (by positivity), neg_add_cancel, Real.rpow_zero]
      calc ((((1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) : ℝ) : ℂ)) *
            ((((1 + ‖ξ‖ ^ 2) ^ (-(t - 1) / 2) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ) : ℝ) : ℂ))
          = ((((1 + ‖ξ‖ ^ 2) ^ ((t - 1) / 2) * (1 + ‖ξ‖ ^ 2) ^ (-(t - 1) / 2)) *
              ((1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (-(m : ℝ)) * (1 + δ * (1 + ‖ξ‖ ^ 2)) ^ (m : ℝ)) : ℝ) : ℂ) := by
            push_cast; ring
        _ = 1 := by rw [hq1, hq2, mul_one]; norm_num
    have hT_B : ∀ y : C87.ChartSpace n,
        TangentialBesselOp.tanBesselL2 (t - 1) δ m B_φ y = S_φ y := by
      intro y
      rw [tanBesselL2_schwartz_eq (t - 1) hδ.le m B_φ y]
      dsimp [B_φ]
      rw [TangentialMultiplier.tangentialMultCLM_comp hσtm1_tg hinv_tg S_φ, h_sym_id]
      change (TangentialMultiplier.tangentialMultCLM (fun _ => (1 : ℂ)) S_φ) y = S_φ y
      rw [TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn (Function.HasTemperateGrowth.const 1) S_φ y]
      change TangentialMultiplier.unitaryFourierMultFn (fun _ => (1 : ℂ)) (fun x' => S_φ (x', y.2)) y.1 = S_φ y
      rw [unitaryFourierMultFn_eq_fourierInvHat]
      simp only [one_mul]
      let s_slice : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E y.2 S_φ
      have hs_eq : (fun x' : E => S_φ (x', y.2)) = (s_slice : E → ℂ) :=
        funext fun x' => (TangentialMultiplier.sliceSchwartzCLM_apply E y.2 S_φ x').symm
      rw [hs_eq]
      exact FourierSobolev.fourierInvHat_fourierHat_eq_of_schwartz s_slice y.1
    have hS_eq : ∀ y : C87.ChartSpace n, S_φ y =
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * φ z) y -
          a_conj y * TangentialBesselOp.tanBesselL2 t δ m φ y := by
      intro y
      dsimp [S_φ, aφ_sch, Ttφ_sch]
      rw [sub_apply, TangentialMultiplier.ccInfMulSchwartz_apply,
        ← tanBesselL2_schwartz_eq t hδ.le m φ y]
      have h1_arg : (TangentialMultiplier.tangentialMultCLM σ_t aφ_sch : C87.ChartSpace n → ℂ) y =
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * φ z) y := by
        rw [← tanBesselL2_schwartz_eq t hδ.le m aφ_sch y]
        congr 1
        ext z
        exact TangentialMultiplier.ccInfMulSchwartz_apply hconj_cd hconj_cs φ z
      rw [h1_arg]
    have hφ_H : MemLp (φ : C87.ChartSpace n → ℂ) 2 (volume.restrict H) :=
      (schwartz_chart_memLp φ).restrict H
    have hconjφ_H : MemLp (fun z => a_conj z * φ z) 2 (volume.restrict H) := by
      have haφ_eq : (aφ_sch : C87.ChartSpace n → ℂ) = fun z => a_conj z * φ z :=
        funext fun z => TangentialMultiplier.ccInfMulSchwartz_apply hconj_cd hconj_cs φ z
      rw [← haφ_eq]
      exact (schwartz_chart_memLp aφ_sch).restrict H
    have hB_H : MemLp (B_φ : C87.ChartSpace n → ℂ) 2 (volume.restrict H) :=
      (schwartz_chart_memLp B_φ).restrict H
    have h_int1 : Integrable (fun y => (a y * TangentialBesselOp.tanBesselL2 t δ m u y) *
        starRingEnd ℂ (φ y)) (volume.restrict H) :=
      haTu_mem.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hφ_H)
    have h_int2 : Integrable (fun y => TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y *
        starRingEnd ℂ (φ y)) (volume.restrict H) :=
      hTau_mem.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hφ_H)
    have h_sym1 : (∫ y in H, (a y * TangentialBesselOp.tanBesselL2 t δ m u y) * starRingEnd ℂ (φ y)) =
        ∫ y in H, u y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * φ z) y) := by
      have hre : (fun y => (a y * TangentialBesselOp.tanBesselL2 t δ m u y) * starRingEnd ℂ (φ y)) =
          fun y => TangentialBesselOp.tanBesselL2 t δ m u y * starRingEnd ℂ (a_conj y * φ y) := by
        ext y; simp [a_conj, map_mul]; ring
      rw [hre]
      exact TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hu hconjφ_H
    have h_sym2 : (∫ y in H, TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y * starRingEnd ℂ (φ y)) =
        ∫ y in H, u y * starRingEnd ℂ (a_conj y * TangentialBesselOp.tanBesselL2 t δ m φ y) := by
      rw [TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hau_mem hφ_H]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp [a_conj, map_mul]; ring
    have h_int_rhs1 : Integrable (fun y => u y *
        starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * φ z) y))
        (volume.restrict H) :=
      hu.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp'
        (tanBesselL2_memLp_halfSpace t m hm hδ hconjφ_H))
    have h_int_rhs2 : Integrable (fun y => u y *
        starRingEnd ℂ (a_conj y * TangentialBesselOp.tanBesselL2 t δ m φ y))
        (volume.restrict H) := by
      have hconj_Tφ : MemLp (fun y => a_conj y * TangentialBesselOp.tanBesselL2 t δ m φ y) 2
          (volume.restrict H) := by
        have hTφ := tanBesselL2_memLp_halfSpace t m hm hδ hφ_H
        refine hTφ.of_le_mul (c := Ma)
          (hconj_cd.continuous.aestronglyMeasurable.restrict.mul hTφ.aestronglyMeasurable) ?_
        filter_upwards with z
        rw [norm_mul]; dsimp [a_conj]; rw [Complex.norm_conj]
        exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
      exact hu.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hconj_Tφ)
    have h_duality_eq : (∫ y in H, G y * starRingEnd ℂ (φ y)) =
        ∫ y in H, TangentialBesselOp.tanBesselL2 (t - 1) δ m u y * starRingEnd ℂ (B_φ y) := by
      have hsub1 : (fun y => G y * starRingEnd ℂ (φ y)) =
          fun y => a y * TangentialBesselOp.tanBesselL2 t δ m u y * starRingEnd ℂ (φ y) -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * u z) y * starRingEnd ℂ (φ y) := by
        ext y; simp [G, sub_mul]
      rw [hsub1, integral_sub h_int1 h_int2, h_sym1, h_sym2, ← integral_sub h_int_rhs1 h_int_rhs2]
      have hsub2 : (fun y => u y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m (fun z => a_conj z * φ z) y) -
            u y * starRingEnd ℂ (a_conj y * TangentialBesselOp.tanBesselL2 t δ m φ y)) =
          fun y => u y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 (t - 1) δ m B_φ y) := by
        ext y; rw [hT_B y, hS_eq y, map_sub, mul_sub]
      rw [hsub2]
      exact (TangentialBesselOp.tanBesselL2_symm_halfSpace (t - 1) m hm1 hδ hu hB_H).symm
    let B_lp : Lp ℂ 2 (volume.restrict H) := hB_H.toLp (B_φ : C87.ChartSpace n → ℂ)
    have h_inner_eq : (∫ y in H, TangentialBesselOp.tanBesselL2 (t - 1) δ m u y * starRingEnd ℂ (B_φ y)) =
        inner ℂ B_lp U_lp := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hB_H.coeFn_toLp, hTm1u_mem.coeFn_toLp] with y hyB hyU
      rw [hyB, hyU, RCLike.inner_apply]
    have hcs : ‖∫ y in H, G y * starRingEnd ℂ (φ y)‖ ≤ ‖B_lp‖ * ‖U_lp‖ := by
      rw [h_duality_eq, h_inner_eq]
      exact norm_inner_le_norm B_lp U_lp
    have hB_norm_le : ‖B_lp‖ ≤ K_sym * (2 : ℝ) ^ p_exp * Ca *
        Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
      let μ := FourierSobolev.dbarMeasureE E
      have h_slice_bound : ∀ r : ℝ,
          ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => B_φ (x', r)) ξ‖ₑ ^ 2 ∂μ ≤
            ENNReal.ofReal C *
              ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2 ∂μ := by
        intro r
        obtain ⟨hs_r, hcs_r⟩ := slice_contDiff_hasCompactSupport hconj_cd hconj_cs r
        let a_r_sch : 𝓢(E, ℂ) := TangentialMultiplier.ccInfToSchwartz hs_r hcs_r
        have ha_r_eq : (fun x' : E => a_conj (x', r)) = (a_r_sch : E → ℂ) :=
          funext fun x' => (TangentialMultiplier.ccInfToSchwartz_apply hs_r hcs_r x').symm
        let sφ : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r φ
        have hS_hat : ∀ ξ : E,
            FourierSobolev.fourierHat (fun x' => S_φ (x', r)) ξ =
              ∫ ζ : E, (σ_t ξ - σ_t ζ) *
                FourierSobolev.fourierHat (fun x' => a_conj (x', r)) (ξ - ζ) *
                FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ ∂μ :=
          fun ξ => by
            dsimp [S_φ, aφ_sch, Ttφ_sch]
            exact fourierHat_slice_tangentialMult_comm hσt_tg hconj_cd hconj_cs φ r ξ
        have hB_hat : ∀ ξ : E,
            FourierSobolev.fourierHat (fun x' => B_φ (x', r)) ξ =
              ∫ ζ : E, (invSym ξ * (σ_t ξ - σ_t ζ) *
                FourierSobolev.fourierHat (fun x' => a_conj (x', r)) (ξ - ζ)) *
                FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ ∂μ := by
          intro ξ
          dsimp [B_φ]
          rw [fourierHat_slice_tangentialMultCLM hinv_tg S_φ r ξ, hS_hat ξ, ← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
          ring
        let F_ker : E → ℝ≥0∞ := fun η =>
          ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖η‖ ^ 2) ^ (M_exp / 2)) *
            ‖FourierSobolev.fourierHat (fun x' => a_conj (x', r)) η‖ₑ
        let G_φ : E → ℝ≥0∞ := fun ζ =>
          ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ‖ₑ
        have hF_meas : AEMeasurable F_ker μ := by
          have h1 : Measurable (fun η : E => ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖η‖ ^ 2) ^ (M_exp / 2))) :=
            (continuous_const.mul (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
              fun η => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖η‖))))).measurable.ennreal_ofReal
          have h2 : Measurable (fun η : E => ‖FourierSobolev.fourierHat (fun x' => a_conj (x', r)) η‖ₑ) := by
            rw [ha_r_eq]
            exact (FourierSobolev.continuous_fourierHat a_r_sch.integrable).measurable.enorm
          exact (h1.mul h2).aemeasurable
        have hG_meas : AEMeasurable G_φ μ :=
          (FourierSobolev.continuous_fourierHat sφ.integrable).measurable.enorm.aemeasurable
        have hpt_ker : ∀ ξ ζ : E,
            ‖invSym ξ * (σ_t ξ - σ_t ζ)‖ ≤ K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2) := by
          intro ξ ζ
          have hdiff := tanRegSymbol_diff_bound t m hδ.le ζ ξ
          have hinv_σ : ‖invSym ξ‖ * ‖σ_tm1 ξ‖ = 1 := by
            rw [← norm_mul, mul_comm]
            have h1 := congrFun h_sym_id ξ
            dsimp at h1
            rw [h1, norm_one]
          rw [norm_mul, norm_sub_rev (σ_t ξ) (σ_t ζ)]
          calc ‖invSym ξ‖ * ‖σ_t ζ - σ_t ξ‖
              ≤ ‖invSym ξ‖ * (K_sym * (2 : ℝ) ^ p_exp * ‖ζ - ξ‖ *
                  (1 + ‖ζ - ξ‖ ^ 2) ^ p_exp * ‖σ_tm1 ξ‖) :=
                mul_le_mul_of_nonneg_left hdiff (norm_nonneg _)
            _ = (‖invSym ξ‖ * ‖σ_tm1 ξ‖) * (K_sym * (2 : ℝ) ^ p_exp * ‖ξ - ζ‖ *
                  (1 + ‖ξ - ζ‖ ^ 2) ^ p_exp) := by
                rw [norm_sub_rev ζ ξ]; ring
            _ = K_sym * (2 : ℝ) ^ p_exp * (‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ p_exp) := by
                rw [hinv_σ, one_mul]; ring
            _ ≤ K_sym * (2 : ℝ) ^ p_exp * ((1 + ‖ξ - ζ‖ ^ 2) ^ (1 / 2 : ℝ) *
                  (1 + ‖ξ - ζ‖ ^ 2) ^ p_exp) := by
                gcongr
                exact norm_le_rpow_half (ξ - ζ)
            _ = K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2) := by
                rw [← Real.rpow_add (by positivity)]
                congr 2
                dsimp [M_exp, p_exp]; ring
        have h_pt_slice : ∀ ξ : E,
            ‖FourierSobolev.fourierHat (fun x' => B_φ (x', r)) ξ‖ₑ ^ 2 ≤
              (∫⁻ ζ : E, F_ker (ξ - ζ) * G_φ ζ ∂μ) ^ 2 := by
          intro ξ
          refine pow_le_pow_left' ?_ 2
          rw [hB_hat ξ]
          calc ‖∫ ζ : E, (invSym ξ * (σ_t ξ - σ_t ζ) *
                  FourierSobolev.fourierHat (fun x' => a_conj (x', r)) (ξ - ζ)) *
                  FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ ∂μ‖ₑ
              ≤ ∫⁻ ζ : E, ‖(invSym ξ * (σ_t ξ - σ_t ζ) *
                  FourierSobolev.fourierHat (fun x' => a_conj (x', r)) (ξ - ζ)) *
                  FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ‖ₑ ∂μ :=
                enorm_integral_le_lintegral_enorm _
            _ ≤ ∫⁻ ζ : E, F_ker (ξ - ζ) * G_φ ζ ∂μ := by
                refine lintegral_mono fun ζ => ?_
                rw [enorm_mul, enorm_mul]
                dsimp [F_ker, G_φ]
                have hpt_en : ‖invSym ξ * (σ_t ξ - σ_t ζ)‖ₑ ≤
                    ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2)) := by
                  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hpt_ker ξ ζ)
                calc ‖invSym ξ * (σ_t ξ - σ_t ζ)‖ₑ *
                      ‖FourierSobolev.fourierHat (fun x' => a_conj (x', r)) (ξ - ζ)‖ₑ *
                      ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ‖ₑ
                    ≤ ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2)) *
                        ‖FourierSobolev.fourierHat (fun x' => a_conj (x', r)) (ξ - ζ)‖ₑ *
                        ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ζ‖ₑ := by gcongr
                  _ = _ := by ring
        have hF_L1 : (∫⁻ η : E, F_ker η ∂μ) ≤ ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * Ca) := by
          have hF_eq : F_ker = fun η => ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp) *
              (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (M_exp / 2)) *
                ‖FourierSobolev.fourierHat (fun x' => a_conj (x', r)) η‖ₑ) := by
            ext η; dsimp [F_ker]; rw [ENNReal.ofReal_mul (by dsimp [K_sym]; positivity), mul_assoc]
          rw [hF_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (mul_le_mul_of_nonneg_left (hCa r).2 zero_le).trans_eq ?_
          rw [← ENNReal.ofReal_mul (by dsimp [K_sym]; positivity)]
        calc ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => B_φ (x', r)) ξ‖ₑ ^ 2 ∂μ
            ≤ ∫⁻ ξ : E, (∫⁻ ζ : E, F_ker (ξ - ζ) * G_φ ζ ∂μ) ^ 2 ∂μ :=
              lintegral_mono h_pt_slice
          _ ≤ (∫⁻ η : E, F_ker η ∂μ) ^ 2 * ∫⁻ ζ : E, G_φ ζ ^ 2 ∂μ :=
              FourierSobolev.lintegral_convolution_sq_le hF_meas hG_meas
          _ ≤ (ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * Ca)) ^ 2 * ∫⁻ ζ : E, G_φ ζ ^ 2 ∂μ :=
              mul_le_mul_of_nonneg_right (by gcongr) zero_le
          _ = ENNReal.ofReal C *
                ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2 ∂μ := by
              rw [← ENNReal.ofReal_pow (by dsimp [K_sym]; positivity)]
      have hB_chart_le : ∫⁻ y : C87.ChartSpace n, ‖B_φ y‖ₑ ^ 2 ∂volume ≤
          ENNReal.ofReal (C * ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
        rw [lintegral_enorm_sq_chart_eq_slices B_φ]
        calc ∫⁻ r : ℝ, ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => B_φ (x', r)) ξ‖ₑ ^ 2 ∂μ ∂volume
            ≤ ∫⁻ r : ℝ, ENNReal.ofReal C *
                ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2 ∂μ ∂volume :=
              lintegral_mono h_slice_bound
          _ = ENNReal.ofReal C *
                ∫⁻ r : ℝ, ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => φ (x', r)) ξ‖ₑ ^ 2 ∂μ ∂volume :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal C * ∫⁻ y : C87.ChartSpace n, ‖φ y‖ₑ ^ 2 ∂volume := by
              rw [← lintegral_enorm_sq_chart_eq_slices φ]
          _ = ENNReal.ofReal C * ENNReal.ofReal (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
              congr 1
              have hi := (schwartz_chart_memLp φ).norm.integrable_sq
              rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _ => by positivity)]
              refine lintegral_congr fun y => ?_; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          _ = ENNReal.ofReal (C * ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) :=
              (ENNReal.ofReal_mul hC_nn).symm
      have hB_en_le : ENNReal.ofReal (‖B_lp‖ ^ 2) ≤
          ENNReal.ofReal (C * ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
        rw [memLp_sq_norm_toLp hB_H]
        exact (setLIntegral_le_lintegral H (fun y => ‖B_φ y‖ₑ ^ 2)).trans hB_chart_le
      have hB_sq_le : ‖B_lp‖ ^ 2 ≤ C * ∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_nn (integral_nonneg fun _ => sq_nonneg _))).mp hB_en_le
      have h_sqrt := Real.sqrt_le_sqrt hB_sq_le
      rw [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_mul hC_nn,
        show C = (K_sym * (2 : ℝ) ^ p_exp * Ca) ^ 2 from rfl,
        Real.sqrt_sq (by dsimp [K_sym]; positivity)] at h_sqrt
      exact h_sqrt
    calc ‖∫ y in H, G y * starRingEnd ℂ (φ y)‖
        ≤ ‖B_lp‖ * ‖U_lp‖ := hcs
      _ ≤ (K_sym * (2 : ℝ) ^ p_exp * Ca * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2)) * ‖U_lp‖ :=
          mul_le_mul_of_nonneg_right hB_norm_le (norm_nonneg _)
      _ = B_const * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by dsimp [B_const]; ring
  calc ∫⁻ y in H, ‖G y‖ₑ ^ 2 ∂volume
      ≤ ENNReal.ofReal (B_const ^ 2) := lintegral_enorm_sq_le_of_schwartz_duality hG_mem hB_nn h_duality
    _ = ENNReal.ofReal C * ENNReal.ofReal (‖U_lp‖ ^ 2) := by
        have hB_sq : B_const ^ 2 = C * ‖U_lp‖ ^ 2 := by dsimp [B_const, C]; ring
        rw [hB_sq, ENNReal.ofReal_mul hC_nn]
    _ = ENNReal.ofReal C * ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m u y‖ₑ ^ 2 ∂volume := by
        rw [hU_sq]
    _ ≤ ENNReal.ofReal C *
          ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m u y‖ₑ ^ 2) +
           (∫⁻ y in H, ‖u y‖ₑ ^ 2)) :=
        mul_le_mul_of_nonneg_left le_self_add zero_le

section CoeffCommutator

private lemma enorm_add_sq_le (z w : ℂ) :
    ‖z + w‖ₑ ^ 2 ≤ 2 * (‖z‖ₑ ^ 2 + ‖w‖ₑ ^ 2) := by
  have h1 : ‖z + w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    have htri := norm_add_le z w
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hsq, sq_nonneg (‖z‖ - ‖w‖), norm_nonneg z, norm_nonneg w]
  have h_en := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm] at h_en
  simpa using h_en

private lemma enorm_sub_sq_le (z w : ℂ) :
    ‖z - w‖ₑ ^ 2 ≤ 2 * (‖z‖ₑ ^ 2 + ‖w‖ₑ ^ 2) := by
  simpa [sub_eq_add_neg, enorm_neg] using enorm_add_sq_le z (-w)

private lemma enorm_add3_sq_le (z₁ z₂ z₃ : ℂ) :
    ‖z₁ + z₂ + z₃‖ₑ ^ 2 ≤ 3 * (‖z₁‖ₑ ^ 2 + ‖z₂‖ₑ ^ 2 + ‖z₃‖ₑ ^ 2) := by
  have htri1 : ‖z₁ + z₂ + z₃‖ ≤ ‖z₁‖ + ‖z₂‖ + ‖z₃‖ := by
    linarith [norm_add_le (z₁ + z₂) z₃, norm_add_le z₁ z₂]
  have h1 : ‖z₁ + z₂ + z₃‖ ^ 2 ≤ 3 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2) := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri1 2
    nlinarith [hsq, sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₃‖ - ‖z₁‖),
      norm_nonneg z₁, norm_nonneg z₂, norm_nonneg z₃]
  have h_en := ENNReal.ofReal_le_ofReal h1
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h_en
  simpa using h_en

private lemma enorm_mul_approx_sq_le {c : ℝ} (hc : 0 ≤ c) (m x y : ℂ) (hm : ‖m‖ ≤ c) :
    ‖y‖ₑ ^ 2 ≤ 2 * (ENNReal.ofReal (c ^ 2) * ‖x‖ₑ ^ 2 + ‖m * x - y‖ₑ ^ 2) := by
  calc ‖y‖ₑ ^ 2 = ‖m * x - (m * x - y)‖ₑ ^ 2 := by congr 2; ring
    _ ≤ 2 * (‖m * x‖ₑ ^ 2 + ‖m * x - y‖ₑ ^ 2) := enorm_sub_sq_le _ _
    _ ≤ 2 * (ENNReal.ofReal (c ^ 2) * ‖x‖ₑ ^ 2 + ‖m * x - y‖ₑ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (enorm_mul_sq_le_of_norm_le hc hm) le_rfl) zero_le

private lemma lintegral_two_mul_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (c : ℝ≥0∞) (hc : c ≠ ⊤) :
    ∫⁻ y, (2 : ℝ≥0∞) * (c * f y + g y) ∂μ = 2 * (c * (∫⁻ y, f y ∂μ) + (∫⁻ y, g y ∂μ)) := by
  rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left' (hf.const_mul c),
    lintegral_const_mul' _ _ hc]

private lemma lintegral_three_mul_add3 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g h : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁻ y, (3 : ℝ≥0∞) * (f y + g y + h y) ∂μ =
      3 * ((∫⁻ y, f y ∂μ) + (∫⁻ y, g y ∂μ) + (∫⁻ y, h y ∂μ)) := by
  rw [lintegral_const_mul' _ _ (by simp),
    lintegral_add_left' (show AEMeasurable (fun y => f y + g y) μ from hf.add hg),
    lintegral_add_left' hf]

private lemma tanBesselL2_congr_halfSpace {n : ℕ} (t δ : ℝ) (m : ℕ)
    {f g : C87.ChartSpace n → ℂ} (hfg : Set.EqOn f g (C83.W9.HalfSpaceOpen n))
    {y : C87.ChartSpace n} (hy : y ∈ C83.W9.HalfSpaceOpen n) :
    TangentialBesselOp.tanBesselL2 t δ m f y = TangentialBesselOp.tanBesselL2 t δ m g y := by
  classical
  have hy_neg : y.2 < 0 := by simpa [halfSpaceOpen_eq] using hy
  unfold TangentialBesselOp.tanBesselL2 TangentialBesselOp.tanBesselOnRegion
  simp only [hy_neg, ↓reduceIte]
  have hfR : (fun w : C87.ChartSpace n => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) =
      fun w => if w.2 ∈ Set.Iio (0 : ℝ) then g w else 0 := by
    ext w
    by_cases hw : w.2 ∈ Set.Iio (0 : ℝ)
    · simp only [hw, ↓reduceIte]
      exact hfg (by simpa [halfSpaceOpen_eq] using hw)
    · simp [hw]
  have h_slice_fn : ∀ r ∈ Set.Iio (0 : ℝ), (fun x' => f (x', r)) = fun x' => g (x', r) := by
    intro r hr; ext x'; exact hfg (by simpa [halfSpaceOpen_eq] using hr)
  have h_y2_fn : (fun x' => f (x', y.2)) = fun x' => g (x', y.2) := h_slice_fn y.2 hy_neg
  have h_cond : (MeasureTheory.AEStronglyMeasurable
      (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) volume ∧
      ∀ r ∈ Set.Iio (0 : ℝ),
        Integrable (fun x' => f (x', r)) volume ∧
          Integrable (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
            FourierSobolev.fourierHat (fun x' => f (x', r)) ξ)
            (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1)))) ↔
      (MeasureTheory.AEStronglyMeasurable
        (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then g w else 0) volume ∧
        ∀ r ∈ Set.Iio (0 : ℝ),
          Integrable (fun x' => g (x', r)) volume ∧
            Integrable (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
              FourierSobolev.fourierHat (fun x' => g (x', r)) ξ)
              (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1)))) := by
    rw [hfR]
    refine and_congr Iff.rfl (forall₂_congr fun r hr => ?_)
    rw [h_slice_fn r hr]
  by_cases hc : MeasureTheory.AEStronglyMeasurable
      (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) volume ∧
      ∀ r ∈ Set.Iio (0 : ℝ),
        Integrable (fun x' => f (x', r)) volume ∧
          Integrable (fun ξ => TangentialBesselOp.tanRegSymbol t δ m ξ *
            FourierSobolev.fourierHat (fun x' => f (x', r)) ξ)
            (FourierSobolev.dbarMeasureE (C87.TangentialSpace (2 * n - 1)))
  · have hc' := h_cond.mp hc
    have lhs_eq : (if _h1 : _ then
          FourierSobolev.fourierInvHat
            (fun ξ => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ξ *
              FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ) y.1
        else TangentialBesselOp.chartBesselL2Global t δ m
          (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) y) =
        FourierSobolev.fourierInvHat
          (fun ξ => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ξ *
            FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ) y.1 :=
      dite_eq_left_of_eq_true (eq_true hc)
    have rhs_eq : (if _h1 : _ then
          FourierSobolev.fourierInvHat
            (fun ξ => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ξ *
              FourierSobolev.fourierHat (fun x' => g (x', y.2)) ξ) y.1
        else TangentialBesselOp.chartBesselL2Global t δ m
          (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then g w else 0) y) =
        FourierSobolev.fourierInvHat
          (fun ξ => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ξ *
            FourierSobolev.fourierHat (fun x' => g (x', y.2)) ξ) y.1 :=
      dite_eq_left_of_eq_true (eq_true hc')
    exact lhs_eq.trans (by rw [h_y2_fn]; exact rhs_eq.symm)
  · have hc' := mt h_cond.mpr hc
    have lhs_eq : (if _h1 : _ then
          FourierSobolev.fourierInvHat
            (fun ξ => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ξ *
              FourierSobolev.fourierHat (fun x' => f (x', y.2)) ξ) y.1
        else TangentialBesselOp.chartBesselL2Global t δ m
          (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) y) =
        TangentialBesselOp.chartBesselL2Global t δ m
          (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then f w else 0) y :=
      dite_eq_right_of_eq_false (eq_false hc)
    have rhs_eq : (if _h1 : _ then
          FourierSobolev.fourierInvHat
            (fun ξ => TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m ξ *
              FourierSobolev.fourierHat (fun x' => g (x', y.2)) ξ) y.1
        else TangentialBesselOp.chartBesselL2Global t δ m
          (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then g w else 0) y) =
        TangentialBesselOp.chartBesselL2Global t δ m
          (fun w => if w.2 ∈ Set.Iio (0 : ℝ) then g w else 0) y :=
      dite_eq_right_of_eq_false (eq_false hc')
    exact lhs_eq.trans (by rw [hfR]; exact rhs_eq.symm)

private lemma tanBesselL2_sub_halfSpace {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {f g : C87.ChartSpace n → ℂ}
    (hf : MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hg : MemLp g 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) :
    TangentialBesselOp.tanBesselL2 t δ m (fun z => f z - g z) =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)]
      fun y => TangentialBesselOp.tanBesselL2 t δ m f y - TangentialBesselOp.tanBesselL2 t δ m g y := by
  let H := C83.W9.HalfSpaceOpen n
  have hsub_mem : MemLp (fun z => f z - g z) 2 (volume.restrict H) := hf.sub hg
  have hTsub_mem := tanBesselL2_memLp_halfSpace t m hm hδ hsub_mem
  have hTf_mem := tanBesselL2_memLp_halfSpace t m hm hδ hf
  have hTg_mem := tanBesselL2_memLp_halfSpace t m hm hδ hg
  let D : C87.ChartSpace n → ℂ := fun y =>
    TangentialBesselOp.tanBesselL2 t δ m (fun z => f z - g z) y -
      (TangentialBesselOp.tanBesselL2 t δ m f y - TangentialBesselOp.tanBesselL2 t δ m g y)
  have hD_mem : MemLp D 2 (volume.restrict H) := hTsub_mem.sub (hTf_mem.sub hTg_mem)
  have h_duality : ∀ φ : 𝓢(C87.ChartSpace n, ℂ),
      ‖∫ y in H, D y * starRingEnd ℂ (φ y)‖ ≤
        (0 : ℝ) * Real.sqrt (∫ y : C87.ChartSpace n, ‖φ y‖ ^ 2) := by
    intro φ
    have hφ_H : MemLp (φ : C87.ChartSpace n → ℂ) 2 (volume.restrict H) :=
      (schwartz_chart_memLp φ).restrict H
    have hTφ_H : MemLp (TangentialBesselOp.tanBesselL2 t δ m φ) 2 (volume.restrict H) :=
      tanBesselL2_memLp_halfSpace t m hm hδ hφ_H
    have hi1 : Integrable (fun y => TangentialBesselOp.tanBesselL2 t δ m (fun z => f z - g z) y *
        starRingEnd ℂ (φ y)) (volume.restrict H) :=
      hTsub_mem.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hφ_H)
    have hi2 : Integrable (fun y => (TangentialBesselOp.tanBesselL2 t δ m f y -
        TangentialBesselOp.tanBesselL2 t δ m g y) * starRingEnd ℂ (φ y)) (volume.restrict H) :=
      (hTf_mem.sub hTg_mem).integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hφ_H)
    have hi_f : Integrable (fun y => TangentialBesselOp.tanBesselL2 t δ m f y *
        starRingEnd ℂ (φ y)) (volume.restrict H) :=
      hTf_mem.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hφ_H)
    have hi_g : Integrable (fun y => TangentialBesselOp.tanBesselL2 t δ m g y *
        starRingEnd ℂ (φ y)) (volume.restrict H) :=
      hTg_mem.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hφ_H)
    have hi_rf : Integrable (fun y => f y *
        starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m φ y)) (volume.restrict H) :=
      hf.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hTφ_H)
    have hi_rg : Integrable (fun y => g y *
        starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m φ y)) (volume.restrict H) :=
      hg.integrable_mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp_memLp' hTφ_H)
    have h_zero : (∫ y in H, D y * starRingEnd ℂ (φ y)) = 0 := by
      have hs1 : (fun y => D y * starRingEnd ℂ (φ y)) =
          fun y => TangentialBesselOp.tanBesselL2 t δ m (fun z => f z - g z) y * starRingEnd ℂ (φ y) -
            (TangentialBesselOp.tanBesselL2 t δ m f y -
              TangentialBesselOp.tanBesselL2 t δ m g y) * starRingEnd ℂ (φ y) := by
        ext y; simp [D, sub_mul]
      have hs2 : (fun y => (TangentialBesselOp.tanBesselL2 t δ m f y -
            TangentialBesselOp.tanBesselL2 t δ m g y) * starRingEnd ℂ (φ y)) =
          fun y => TangentialBesselOp.tanBesselL2 t δ m f y * starRingEnd ℂ (φ y) -
            TangentialBesselOp.tanBesselL2 t δ m g y * starRingEnd ℂ (φ y) := by
        ext y; simp [sub_mul]
      rw [hs1, integral_sub hi1 hi2, hs2, integral_sub hi_f hi_g,
        TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hsub_mem hφ_H,
        TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hf hφ_H,
        TangentialBesselOp.tanBesselL2_symm_halfSpace t m hm hδ hg hφ_H,
        ← integral_sub hi_rf hi_rg]
      have h_sub_rhs : (fun y => (f y - g y) * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m φ y)) =
          (fun y => f y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m φ y) -
            g y * starRingEnd ℂ (TangentialBesselOp.tanBesselL2 t δ m φ y)) := by
        ext y; simp [sub_mul]
      rw [h_sub_rhs, sub_self]
    rw [h_zero, norm_zero, zero_mul]
  have h_le0 := lintegral_enorm_sq_le_of_schwartz_duality hD_mem le_rfl h_duality
  rw [zero_pow (by norm_num), ENNReal.ofReal_zero] at h_le0
  have h_eq0 : ∫⁻ y in H, ‖D y‖ₑ ^ 2 ∂volume = 0 := le_antisymm h_le0 zero_le
  have h_aem : AEMeasurable (fun y => ‖D y‖ₑ ^ 2) (volume.restrict H) :=
    hD_mem.aestronglyMeasurable.enorm.pow_const 2
  have hae0 := (lintegral_eq_zero_iff' h_aem).mp h_eq0
  filter_upwards [hae0] with y hy
  have hnorm0 : ‖D y‖ₑ = 0 := by simpa using (pow_eq_zero_iff (by norm_num)).mp hy
  exact sub_eq_zero.mp (enorm_eq_zero.mp hnorm0)

private lemma halfSpaceOpen_closure (d : ℕ) :
    closure (C87.halfSpaceOpen d) = Set.univ ×ˢ Set.Iic (0 : ℝ) := by
  have h : C87.halfSpaceOpen d = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [C87.halfSpaceOpen]
  rw [h, closure_prod_eq, closure_univ, closure_Iio]

private lemma eventuallyEq_iteratedFDeriv_eq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (m : ℕ) {f g : E → F} {x : E} (hfg : f =ᶠ[𝓝 x] g) :
    iteratedFDeriv ℝ m f x = iteratedFDeriv ℝ m g x := by
  induction m generalizing x with
  | zero => ext _; simp [hfg.eq_of_nhds]
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    simp only [Function.comp_apply]
    congr 1
    exact Filter.EventuallyEq.fderiv_eq ((eventually_eventually_nhds.mpr hfg).mono fun y hy => ih hy)

private lemma ckInterClosureW9_congr {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f g : E → F}
    (hf : C83.W9.CkInterClosureW9 k I O f) (heq : Set.EqOn f g (O ∩ closure I)) :
    C83.W9.CkInterClosureW9 k I O g := by
  have hOI_sub : O ∩ I ⊆ O ∩ closure I := Set.inter_subset_inter_right O subset_closure
  refine ⟨hf.1.congr fun x hx => (heq (hOI_sub hx)).symm,
    hf.2.1.congr fun x hx => (heq hx).symm, fun m hm1 hmk => ?_⟩
  obtain ⟨Dm, hDm_cont, hDm_eq⟩ := hf.2.2 m hm1 hmk
  refine ⟨Dm, hDm_cont, fun x hx => ?_⟩
  rw [hDm_eq x hx]
  have hev : f =ᶠ[𝓝 x] g := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨O ∩ I, (hO.inter hI).mem_nhds hx, fun z hz => heq (hOI_sub hz)⟩
  exact eventuallyEq_iteratedFDeriv_eq m hev

private lemma ckInterClosureW9_add {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {f g : E → F}
    (hf : C83.W9.CkInterClosureW9 k I O f) (hg : C83.W9.CkInterClosureW9 k I O g) :
    C83.W9.CkInterClosureW9 k I O (f + g) := by
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, fun m hm1 hmk => ?_⟩
  obtain ⟨Df, hDf_cont, hDf_eq⟩ := hf.2.2 m hm1 hmk
  obtain ⟨Dg, hDg_cont, hDg_eq⟩ := hg.2.2 m hm1 hmk
  refine ⟨Df + Dg, hDf_cont.add hDg_cont, fun x hx => ?_⟩
  have hxf : ContDiffAt ℝ m f x := (hf.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by norm_cast)
  have hxg : ContDiffAt ℝ m g x := (hg.1.contDiffAt ((hO.inter hI).mem_nhds hx)).of_le (by norm_cast)
  rw [Pi.add_apply, hDf_eq x hx, hDg_eq x hx, iteratedFDeriv_add_apply hxf hxg]

private lemma ckInterClosureW9_fderiv {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) {k : ℕ} {u : E → F}
    (hu : C83.W9.CkInterClosureW9 (k + 1) I O u) :
    ∃ u₁ : E → (E →L[ℝ] F), C83.W9.CkInterClosureW9 k I O u₁ ∧
      ∀ x ∈ O ∩ I, u₁ x = fderiv ℝ u x := by
  obtain ⟨D₁, hD₁_cont, hD₁_eq⟩ := hu.2.2 1 (by omega) (by omega)
  let u₁ : E → (E →L[ℝ] F) := fun y => continuousMultilinearCurryFin1 ℝ E F (D₁ y)
  have hu₁_eq : ∀ x ∈ O ∩ I, u₁ x = fderiv ℝ u x := by
    intro x hx
    dsimp [u₁]
    rw [hD₁_eq x hx]
    ext v
    rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
    rfl
  have hu₁_cd : ContDiffOn ℝ k u₁ (O ∩ I) := by
    have hfd_cd : ContDiffOn ℝ k (fderiv ℝ u) (O ∩ I) := by
      rw [(hO.inter hI).contDiffOn_iff]
      intro x hx
      exact (hu.1.contDiffAt ((hO.inter hI).mem_nhds hx)).fderiv_right
        (by norm_cast : (k : WithTop ℕ∞) + 1 ≤ ((k + 1 : ℕ) : WithTop ℕ∞))
    exact hfd_cd.congr fun x hx => hu₁_eq x hx
  have hu₁_cont : ContinuousOn u₁ (O ∩ closure I) :=
    (continuousMultilinearCurryFin1 ℝ E F).continuous.comp_continuousOn hD₁_cont
  refine ⟨u₁, ⟨hu₁_cd, hu₁_cont, fun m hm1 hmk => ?_⟩, hu₁_eq⟩
  obtain ⟨Dm₁, hDm₁_cont, hDm₁_eq⟩ := hu.2.2 (m + 1) (by omega) (by omega)
  let Dm : E → E [×m]→L[ℝ] (E →L[ℝ] F) := fun y =>
    continuousMultilinearCurryRightEquiv' ℝ m E F (Dm₁ y)
  refine ⟨Dm, (continuousMultilinearCurryRightEquiv' ℝ m E F).continuous.comp_continuousOn hDm₁_cont,
    fun x hx => ?_⟩
  dsimp [Dm]
  rw [hDm₁_eq x hx, iteratedFDeriv_succ_eq_comp_right]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  have hev : fderiv ℝ u =ᶠ[𝓝 x] u₁ := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨O ∩ I, (hO.inter hI).mem_nhds hx, fun z hz => (hu₁_eq z hz).symm⟩
  exact eventuallyEq_iteratedFDeriv_eq m hev

private lemma ckInterClosureW9_bilinear {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I O : Set E} (hI : IsOpen I) (hO : IsOpen O) (k : ℕ) :
    ∀ {G₁ G₂ G₃ : Type} [NormedAddCommGroup G₁] [NormedSpace ℝ G₁]
      [NormedAddCommGroup G₂] [NormedSpace ℝ G₂]
      [NormedAddCommGroup G₃] [NormedSpace ℝ G₃]
      (B : G₁ →L[ℝ] G₂ →L[ℝ] G₃) {g₁ : E → G₁} {g₂ : E → G₂},
      ContDiff ℝ ∞ g₁ → C83.W9.CkInterClosureW9 k I O g₂ →
      C83.W9.CkInterClosureW9 k I O (fun y => B (g₁ y) (g₂ y)) := by
  induction k with
  | zero =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B g₁ g₂ hg₁ hg₂
    have hcont : ContinuousOn (fun y => B (g₁ y) (g₂ y)) (O ∩ closure I) :=
      (B.continuous.comp hg₁.continuous).continuousOn.clm_apply hg₂.2.1
    have hcd0 : ContDiffOn ℝ (0 : ℕ) (fun y => B (g₁ y) (g₂ y)) (O ∩ I) := by
      rw [Nat.cast_zero, contDiffOn_zero]
      exact (B.continuous.comp hg₁.continuous).continuousOn.clm_apply
        (contDiffOn_zero.mp hg₂.1)
    exact ⟨hcd0, hcont, fun m hm1 hm0 => absurd (hm1.trans hm0) (by decide)⟩
  | succ k ih =>
    intro G₁ G₂ G₃ _ _ _ _ _ _ B g₁ g₂ hg₁ hg₂
    have hcd : ContDiffOn ℝ (k + 1 : ℕ) (fun y => B (g₁ y) (g₂ y)) (O ∩ I) :=
      ((B.contDiff.comp hg₁).contDiffOn.of_le (WithTop.coe_le_coe.mpr le_top)).clm_apply hg₂.1
    have hcont : ContinuousOn (fun y => B (g₁ y) (g₂ y)) (O ∩ closure I) :=
      (B.continuous.comp hg₁.continuous).continuousOn.clm_apply hg₂.2.1
    obtain ⟨u₁, hu₁_ck, hu₁_eq⟩ := ckInterClosureW9_fderiv hI hO hg₂
    let B₁ : G₁ →L[ℝ] (E →L[ℝ] G₂) →L[ℝ] (E →L[ℝ] G₃) :=
      (ContinuousLinearMap.compL ℝ E G₂ G₃).comp B
    let B₂ : (E →L[ℝ] G₁) →L[ℝ] G₂ →L[ℝ] (E →L[ℝ] G₃) :=
      ((ContinuousLinearMap.compL ℝ E G₁ G₃).flip).bilinearComp
        (ContinuousLinearMap.id ℝ (E →L[ℝ] G₁)) B.flip
    have ht1 : C83.W9.CkInterClosureW9 k I O (fun y => B₁ (g₁ y) (u₁ y)) :=
      ih B₁ hg₁ hu₁_ck
    have ht2 : C83.W9.CkInterClosureW9 k I O (fun y => B₂ (fderiv ℝ g₁ y) (g₂ y)) :=
      ih B₂ (hg₁.fderiv_right (by simp))
        ⟨hg₂.1.of_le (by norm_cast; omega), hg₂.2.1, fun m hm1 hmk => hg₂.2.2 m hm1 (by omega)⟩
    have hsum := ckInterClosureW9_add hI hO ht1 ht2
    let D_sum : E → E →L[ℝ] G₃ :=
      (fun y => B₁ (g₁ y) (u₁ y)) + (fun y => B₂ (fderiv ℝ g₁ y) (g₂ y))
    have hD_sum_eq : ∀ x ∈ O ∩ I, D_sum x = fderiv ℝ (fun y => B (g₁ y) (g₂ y)) x := by
      intro x hx
      have hg₁_da : DifferentiableAt ℝ g₁ x := hg₁.differentiable (by simp) x
      have hg₂_da : DifferentiableAt ℝ g₂ x :=
        (hg₂.1.differentiableOn (by norm_cast)).differentiableAt ((hO.inter hI).mem_nhds hx)
      have hfd1 : HasFDerivAt (fun y => B (g₁ y)) (B.comp (fderiv ℝ g₁ x)) x :=
        (B.hasFDerivAt).comp x hg₁_da.hasFDerivAt
      have hfd_tot := hfd1.clm_apply hg₂_da.hasFDerivAt
      rw [hfd_tot.fderiv]
      ext v
      dsimp [D_sum, B₁, B₂]
      rw [hu₁_eq x hx]
      simp
    refine ⟨hcd, hcont, fun m hm1 hmk => ?_⟩
    rcases m with _ | m'
    · exact absurd hm1 (by omega)
    · by_cases hm0 : m' = 0
      · subst hm0
        refine ⟨fun y => (continuousMultilinearCurryFin1 ℝ E G₃).symm (D_sum y),
          (continuousMultilinearCurryFin1 ℝ E G₃).symm.continuous.comp_continuousOn hsum.2.1,
          fun x hx => ?_⟩
        dsimp only
        rw [hD_sum_eq x hx]
        symm
        rw [← (continuousMultilinearCurryFin1 ℝ E G₃).symm_apply_apply (iteratedFDeriv ℝ 1 _ x)]
        congr 1
        ext v
        rw [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        rfl
      · have hm'_ge1 : 1 ≤ m' := Nat.pos_of_ne_zero hm0
        obtain ⟨Dm', hDm'_cont, hDm'_eq⟩ := hsum.2.2 m' hm'_ge1 (by omega)
        refine ⟨fun y => (continuousMultilinearCurryRightEquiv' ℝ m' E G₃).symm (Dm' y),
          (continuousMultilinearCurryRightEquiv' ℝ m' E G₃).symm.continuous.comp_continuousOn hDm'_cont,
          fun x hx => ?_⟩
        dsimp only
        rw [hDm'_eq x hx, iteratedFDeriv_succ_eq_comp_right]
        simp only [Function.comp_apply]
        congr 1
        have hev : fderiv ℝ (fun y => B (g₁ y) (g₂ y)) =ᶠ[𝓝 x] D_sum :=
          Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨O ∩ I, (hO.inter hI).mem_nhds hx, fun z hz => (hD_sum_eq z hz).symm⟩
        exact eventuallyEq_iteratedFDeriv_eq m' hev.symm

private lemma continuousOn_open_cover_inter {E F : Type*}
    [TopologicalSpace E] [TopologicalSpace F]
    {V W S : Set E} (hV : IsOpen V) (hW : IsOpen W) (hcover : V ∪ W = Set.univ)
    {f : E → F} (hfV : ContinuousOn f (V ∩ S)) (hfW : ContinuousOn f (W ∩ S)) :
    ContinuousOn f S := by
  intro x hx
  have hx_cov : x ∈ V ∪ W := by rw [hcover]; trivial
  rcases hx_cov with hxV | hxW
  · rw [← continuousWithinAt_inter (hV.mem_nhds hxV), Set.inter_comm S V]
    exact hfV x ⟨hxV, hx⟩
  · rw [← continuousWithinAt_inter (hW.mem_nhds hxW), Set.inter_comm S W]
    exact hfW x ⟨hxW, hx⟩

private lemma smoothHalfSpace_mul_cutoff_seeley {n : ℕ}
    {V : Set (C87.ChartSpace n)} (hV : IsOpen V) {u : C87.ChartSpace n → ℂ}
    (hu : C83.W9.SmoothOnHalfSpaceW9 V u)
    {ψ : C87.ChartSpace n → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hψ_sub : tsupport ψ ⊆ V) :
    ∃ F₀ : 𝓢(C87.ChartSpace n, ℂ), ∀ y : C87.ChartSpace n, y.2 ≤ 0 → F₀ y = ψ y * u y := by
  let E := C87.TangentialSpace (2 * n - 1)
  let I : Set (C87.ChartSpace n) := C87.halfSpaceOpen (2 * n - 1)
  have hI_open : IsOpen I := isOpen_Iio.preimage continuous_snd
  have hI_eq : I = Set.univ ×ˢ Set.Iio (0 : ℝ) := by
    ext y; simp [I, C87.halfSpaceOpen]
  have hI_cl : closure I = Set.univ ×ˢ Set.Iic (0 : ℝ) := halfSpaceOpen_closure (2 * n - 1)
  let W : Set (C87.ChartSpace n) := (tsupport ψ)ᶜ
  have hW_open : IsOpen W := (isClosed_tsupport ψ).isOpen_compl
  have hcover : V ∪ W = Set.univ := by
    ext y; by_cases hy : y ∈ tsupport ψ
    · simp [hψ_sub hy]
    · simp [W, hy]
  let f : C87.ChartSpace n → ℂ := fun y => ψ y * u y
  have hck : ∀ k : ℕ, C83.W9.CkInterClosureW9 k I V f := by
    intro k
    exact ckInterClosureW9_bilinear hI_open hV k (ContinuousLinearMap.mul ℝ ℂ) hψ_cd (hu k)
  have hf_W_zero : ∀ y ∈ W, f =ᶠ[𝓝 y] 0 := by
    intro y hy
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨W, hW_open.mem_nhds hy, fun z hz => ?_⟩
    simp [f, image_eq_zero_of_notMem_tsupport hz]
  have hf_smooth : ContDiffOn ℝ ∞ f (Set.univ ×ˢ Set.Iio 0) := by
    rw [contDiffOn_infty]
    intro k
    rw [← hI_eq, hI_open.contDiffOn_iff]
    intro y hyI
    by_cases hyV : y ∈ V
    · exact (hck k).1.contDiffAt ((hV.inter hI_open).mem_nhds ⟨hyV, hyI⟩)
    · have hyW : y ∈ W := fun hmem => hyV (hψ_sub hmem)
      exact (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (hf_W_zero y hyW)
  have hD₀_cont : ContinuousOn f (Set.univ ×ˢ Set.Iic 0) := by
    refine continuousOn_open_cover_inter hV hW_open hcover ?_ ?_
    · rw [← hI_cl]; exact (hck 0).2.1
    · have h0 : ContinuousOn (fun _ : C87.ChartSpace n => (0 : ℂ)) (W ∩ (Set.univ ×ˢ Set.Iic 0)) :=
        continuousOn_const
      exact h0.congr fun y hy => by simp [f, image_eq_zero_of_notMem_tsupport hy.1]
  have hf_derivs : ∀ m : ℕ, 1 ≤ m →
      ∃ Dm : C87.ChartSpace n → (C87.ChartSpace n [×m]→L[ℝ] ℂ),
        ContinuousOn Dm (Set.univ ×ˢ Set.Iic 0) ∧
          ∀ y ∈ Set.univ ×ˢ Set.Iio 0, Dm y = iteratedFDeriv ℝ m f y := by
    intro m hm1
    classical
    obtain ⟨Dm_V, hDm_V_cont, hDm_V_eq⟩ := (hck m).2.2 m hm1 le_rfl
    let Dm : C87.ChartSpace n → (C87.ChartSpace n [×m]→L[ℝ] ℂ) := fun y =>
      if y ∈ tsupport ψ then Dm_V y else 0
    have hDm_V_zero : ∀ y ∈ V ∩ closure I, y ∈ W → Dm_V y = 0 := by
      intro y hyVcl hyW
      let seq : ℕ → C87.ChartSpace n := fun k => (y.1, y.2 - 1 / ((k : ℝ) + 1))
      have htend : Tendsto seq atTop (𝓝 y) := by
        have h1 : Tendsto (fun k : ℕ => y.1) atTop (𝓝 y.1) := tendsto_const_nhds
        have h2 : Tendsto (fun k : ℕ => y.2 - 1 / ((k : ℝ) + 1)) atTop (𝓝 (y.2 - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [seq] using h1.prodMk_nhds h2
      have h_ev : ∀ᶠ k in atTop, seq k ∈ V ∩ closure I ∧ Dm_V (seq k) = 0 := by
        have h_vw : ∀ᶠ k in atTop, seq k ∈ V ∩ W := htend ((hV.inter hW_open).mem_nhds ⟨hyVcl.1, hyW⟩)
        filter_upwards [h_vw] with k hk
        have hy_le : y.2 ≤ 0 := by
          have := hyVcl.2; rw [hI_cl] at this; exact this.2
        have hseq_lt : (seq k).2 < 0 := by
          dsimp [seq]
          linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
        have hseq_I : seq k ∈ I := by simpa [hI_eq] using hseq_lt
        refine ⟨⟨hk.1, subset_closure hseq_I⟩, ?_⟩
        rw [hDm_V_eq (seq k) ⟨hk.1, hseq_I⟩, eventuallyEq_iteratedFDeriv_eq m (hf_W_zero (seq k) hk.2)]
        simp
      have h_cont_lim : Tendsto (fun k => Dm_V (seq k)) atTop (𝓝 (Dm_V y)) :=
        (hDm_V_cont y hyVcl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
          (h_ev.mono fun _ hk => hk.1))
      have h_zero_lim : Tendsto (fun k => Dm_V (seq k)) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (h_ev.mono fun _ hk => hk.2.symm)
      exact tendsto_nhds_unique h_cont_lim h_zero_lim
    refine ⟨Dm, ?_, fun y hy => ?_⟩
    · refine continuousOn_open_cover_inter hV hW_open hcover ?_ ?_
      · rw [← hI_cl]
        refine hDm_V_cont.congr fun y hy => ?_
        by_cases hmem : y ∈ tsupport ψ
        · simp only [Dm, hmem, ↓reduceIte]
        · simp only [Dm, hmem, ↓reduceIte]; exact (hDm_V_zero y hy hmem).symm
      · have h0 : ContinuousOn (fun _ : C87.ChartSpace n => (0 : C87.ChartSpace n [×m]→L[ℝ] ℂ))
            (W ∩ (Set.univ ×ˢ Set.Iic 0)) := continuousOn_const
        refine h0.congr fun y hy => ?_
        have hnot : y ∉ tsupport ψ := hy.1
        simp only [Dm, hnot, ↓reduceIte]
    · by_cases hmem : y ∈ tsupport ψ
      · have hyI : y ∈ I := by rwa [hI_eq]
        simp only [Dm, hmem, ↓reduceIte]
        exact hDm_V_eq y ⟨hψ_sub hmem, hyI⟩
      · simp only [Dm, hmem, ↓reduceIte, eventuallyEq_iteratedFDeriv_eq m (hf_W_zero y hmem)]
        simp
  obtain ⟨G, hG_cd, _, hG_eq_cl⟩ := FourierSobolev.seeley_prod_open hf_smooth hD₀_cont (fun _ _ => rfl) hf_derivs
  obtain ⟨η, hη_cd, hη_cs, _, _, Uη, _, hη_sub, hη_eq1⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff hψ_cs.isCompact isOpen_univ (Set.subset_univ _)
  let F : C87.ChartSpace n → ℂ := fun y => (η y : ℂ) * G y
  have hF_cd : ContDiff ℝ ∞ F := (Complex.ofRealCLM.contDiff.comp hη_cd).mul hG_cd
  have hF_cs : HasCompactSupport F := (hη_cs.comp_left (Complex.ofReal_zero)).mul_right
  refine ⟨TangentialMultiplier.ccInfToSchwartz hF_cd hF_cs, fun y hy => ?_⟩
  rw [TangentialMultiplier.ccInfToSchwartz_apply]
  dsimp [F]
  have hy_cl : y ∈ Set.univ ×ˢ Set.Iic (0 : ℝ) := ⟨Set.mem_univ _, hy⟩
  rw [hG_eq_cl hy_cl]
  by_cases hmem : y ∈ tsupport ψ
  · rw [hη_eq1 y (hη_sub hmem), Complex.ofReal_one, one_mul]
  · simp [f, image_eq_zero_of_notMem_tsupport hmem]

private lemma tanBesselL2_comm_lineDeriv_bound {n : ℕ} (t : ℝ) (m : ℕ)
    {a : C87.ChartSpace n → ℂ} (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ (i : Fin (2 * n - 1)) (F₀ : 𝓢(C87.ChartSpace n, ℂ)),
      let ei : C87.ChartSpace n := (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))
      let DiF₀ : 𝓢(C87.ChartSpace n, ℂ) := LineDeriv.lineDerivOp ei F₀
      ∫⁻ y in C83.W9.HalfSpaceOpen n,
        ‖a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y‖ₑ ^ 2 ≤
        ENNReal.ofReal C *
          ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖TangentialBesselOp.tanBesselL2 t δ m F₀ y‖ₑ ^ 2 := by
  let E := C87.TangentialSpace (2 * n - 1)
  let H := C83.W9.HalfSpaceOpen n
  let μ := FourierSobolev.dbarMeasureE E
  let K_sym : ℝ := |t| + 2 * (m : ℝ)
  let p_exp : ℝ := |t - 1| / 2 + (m : ℝ)
  let M_exp : ℝ := |t - 1| + 2 * (m : ℝ) + 1
  obtain ⟨Ca, hCa_nn, hCa⟩ := uniform_weighted_fourierHat_L1_bound ha_cd ha_cs M_exp
  let C : ℝ := (K_sym * (2 : ℝ) ^ p_exp * Ca) ^ 2
  refine ⟨C, sq_nonneg _, fun {δ} hδ i F₀ => ?_⟩
  intro ei DiF₀
  let σ_t := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m
  let σ_tm1 := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) (t - 1) δ m
  have hσt_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le m
  let G_sch : 𝓢(C87.ChartSpace n, ℂ) :=
    TangentialMultiplier.tangentialMultCLM σ_t (TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs DiF₀) -
      TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs (TangentialMultiplier.tangentialMultCLM σ_t DiF₀)
  have hG_norm : ∀ y : C87.ChartSpace n,
      ‖a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y‖ₑ = ‖G_sch y‖ₑ := by
    intro y
    rw [← enorm_neg, neg_sub]
    congr 1
    dsimp [G_sch]
    rw [sub_apply, TangentialMultiplier.ccInfMulSchwartz_apply, ← tanBesselL2_schwartz_eq t hδ.le m DiF₀ y]
    have h1 : (TangentialMultiplier.tangentialMultCLM σ_t
          (TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs DiF₀) : C87.ChartSpace n → ℂ) y =
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y := by
      rw [← tanBesselL2_schwartz_eq t hδ.le m (TangentialMultiplier.ccInfMulSchwartz ha_cd ha_cs DiF₀) y]
      congr 1; ext z; exact TangentialMultiplier.ccInfMulSchwartz_apply ha_cd ha_cs DiF₀ z
    rw [h1]
  let TF₀_sch : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM σ_t F₀
  have hTF₀_eq : ∀ y : C87.ChartSpace n, TF₀_sch y = TangentialBesselOp.tanBesselL2 t δ m F₀ y :=
    fun y => (tanBesselL2_schwartz_eq t hδ.le m F₀ y).symm
  have h_slice_bound : ∀ r : ℝ,
      ∫⁻ x' : E, ‖G_sch (x', r)‖ₑ ^ 2 ∂volume ≤
        ENNReal.ofReal C * ∫⁻ x' : E, ‖TF₀_sch (x', r)‖ₑ ^ 2 ∂volume := by
    intro r
    rw [lintegral_enorm_sq_fourierHat_slice_eq G_sch r,
      lintegral_enorm_sq_fourierHat_slice_eq TF₀_sch r]
    obtain ⟨hs_r, hcs_r⟩ := slice_contDiff_hasCompactSupport ha_cd ha_cs r
    let a_r_sch : 𝓢(E, ℂ) := TangentialMultiplier.ccInfToSchwartz hs_r hcs_r
    have ha_r_eq : (a_r_sch : E → ℂ) = fun x' => a (x', r) :=
      funext fun x' => TangentialMultiplier.ccInfToSchwartz_apply hs_r hcs_r x'
    let sF₀ : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r F₀
    have hsF₀_eq : (sF₀ : E → ℂ) = fun x' => F₀ (x', r) :=
      funext fun x' => TangentialMultiplier.sliceSchwartzCLM_apply E r F₀ x'
    let sTF₀ : 𝓢(E, ℂ) := TangentialMultiplier.sliceSchwartzCLM E r TF₀_sch
    have hsTF₀_eq : (sTF₀ : E → ℂ) = fun x' => TF₀_sch (x', r) :=
      funext fun x' => TangentialMultiplier.sliceSchwartzCLM_apply E r TF₀_sch x'
    have hDiF₀_hat : ∀ ζ : E,
        FourierSobolev.fourierHat (fun x' => DiF₀ (x', r)) ζ =
          (Complex.I * (ζ i : ℂ)) * FourierSobolev.fourierHat (fun x' => F₀ (x', r)) ζ := by
      intro ζ
      have h_slice_eq : (fun x' : E => DiF₀ (x', r)) =
          FourierSobolev.coordDeriv i (sF₀ : E → ℂ) := by
        ext x'
        dsimp [DiF₀]
        rw [SchwartzMap.lineDerivOp_apply,
          ((F₀.smooth 1).differentiable (by simp) (x', r)).lineDeriv_eq_fderiv]
        have hdd := dirDeriv_slice_eq_coordDeriv (F₀.smooth ⊤) i 1 r x'
        simp only [Function.iterate_one, dirDeriv] at hdd
        rw [← hsF₀_eq] at hdd
        exact hdd.symm
      rw [h_slice_eq]
      have hdf : Integrable (fderiv ℝ (sF₀ : E → ℂ)) volume := by
        have hi := (SchwartzMap.fderivCLM ℝ E ℂ sF₀).integrable (μ := volume)
        exact hi.congr (Filter.Eventually.of_forall fun x' => SchwartzMap.fderivCLM_apply ℝ sF₀ x')
      have hcd_hat := FourierSobolev.fourierHat_coordDeriv sF₀.integrable
        ((sF₀.smooth 1).differentiable (by simp)) hdf i ζ
      rwa [hsF₀_eq] at hcd_hat
    have hG_hat : ∀ ξ : E,
        FourierSobolev.fourierHat (fun x' => G_sch (x', r)) ξ =
          ∫ ζ : E, (σ_t ξ - σ_t ζ) * (Complex.I * (ζ i : ℂ)) *
            FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
            FourierSobolev.fourierHat (fun x' => F₀ (x', r)) ζ ∂μ := by
      intro ξ
      dsimp [G_sch]
      rw [fourierHat_slice_tangentialMult_comm hσt_tg ha_cd ha_cs DiF₀ r ξ]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      dsimp only
      rw [hDiF₀_hat ζ]; ring
    let F_ker : E → ℝ≥0∞ := fun η =>
      ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖η‖ ^ 2) ^ (M_exp / 2)) *
        ‖FourierSobolev.fourierHat (fun x' => a (x', r)) η‖ₑ
    let G_F₀ : E → ℝ≥0∞ := fun ζ =>
      ‖FourierSobolev.fourierHat (fun x' => TF₀_sch (x', r)) ζ‖ₑ
    have hF_meas : AEMeasurable F_ker μ := by
      have h1 : Measurable (fun η : E => ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖η‖ ^ 2) ^ (M_exp / 2))) :=
        (continuous_const.mul (Continuous.rpow_const (continuous_const.add (continuous_norm.pow 2))
          fun η => Or.inl (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg ‖η‖))))).measurable.ennreal_ofReal
      have h2 : Measurable (fun η : E => ‖FourierSobolev.fourierHat (fun x' => a (x', r)) η‖ₑ) := by
        rw [← ha_r_eq]
        exact (FourierSobolev.continuous_fourierHat a_r_sch.integrable).measurable.enorm
      exact (h1.mul h2).aemeasurable
    have hG_meas : AEMeasurable G_F₀ μ := by
      dsimp [G_F₀]
      rw [← hsTF₀_eq]
      exact (FourierSobolev.continuous_fourierHat sTF₀.integrable).measurable.enorm.aemeasurable
    have hpt_ker : ∀ ξ ζ : E,
        ‖(σ_t ξ - σ_t ζ) * (Complex.I * (ζ i : ℂ))‖ ≤
          (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2)) * ‖σ_t ζ‖ := by
      intro ξ ζ
      have hdiff := tanRegSymbol_diff_bound t m hδ.le ξ ζ
      have hζ_norm : ‖Complex.I * (ζ i : ℂ)‖ ≤ (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
        exact (PiLp.norm_apply_le ζ i).trans (norm_le_rpow_half ζ)
      have hσ_mul : ‖σ_tm1 ζ‖ * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) = ‖σ_t ζ‖ := by
        dsimp [σ_tm1, σ_t]
        rw [tanRegSymbol_eq_ofReal, tanRegSymbol_eq_ofReal, Complex.norm_real, Complex.norm_real]
        unfold tanRegReal
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
        calc ((1 + ‖ζ‖ ^ 2) ^ ((t - 1) / 2) * (1 + δ * (1 + ‖ζ‖ ^ 2)) ^ (-(m : ℝ))) *
              (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ)
            = ((1 + ‖ζ‖ ^ 2) ^ ((t - 1) / 2) * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ)) *
                (1 + δ * (1 + ‖ζ‖ ^ 2)) ^ (-(m : ℝ)) := by ring
          _ = (1 + ‖ζ‖ ^ 2) ^ (t / 2) * (1 + δ * (1 + ‖ζ‖ ^ 2)) ^ (-(m : ℝ)) := by
                rw [← Real.rpow_add (by positivity)]; congr 2; ring
      rw [norm_mul]
      calc ‖σ_t ξ - σ_t ζ‖ * ‖Complex.I * (ζ i : ℂ)‖
          ≤ (K_sym * (2 : ℝ) ^ p_exp * ‖ξ - ζ‖ * (1 + ‖ξ - ζ‖ ^ 2) ^ p_exp * ‖σ_tm1 ζ‖) *
              (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) :=
            mul_le_mul hdiff hζ_norm (norm_nonneg _) (by positivity)
        _ ≤ (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (1 / 2 : ℝ) *
              (1 + ‖ξ - ζ‖ ^ 2) ^ p_exp * ‖σ_tm1 ζ‖) * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ) := by
            gcongr; exact norm_le_rpow_half (ξ - ζ)
        _ = (K_sym * (2 : ℝ) ^ p_exp * ((1 + ‖ξ - ζ‖ ^ 2) ^ (1 / 2 : ℝ) *
              (1 + ‖ξ - ζ‖ ^ 2) ^ p_exp)) * (‖σ_tm1 ζ‖ * (1 + ‖ζ‖ ^ 2) ^ (1 / 2 : ℝ)) := by ring
        _ = (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2)) * ‖σ_t ζ‖ := by
            rw [← Real.rpow_add (by positivity), hσ_mul]
            congr 3; dsimp [M_exp, p_exp]; ring
    have h_pt_slice : ∀ ξ : E,
        ‖FourierSobolev.fourierHat (fun x' => G_sch (x', r)) ξ‖ₑ ^ 2 ≤
          (∫⁻ ζ : E, F_ker (ξ - ζ) * G_F₀ ζ ∂μ) ^ 2 := by
      intro ξ
      refine pow_le_pow_left₀ zero_le ?_ 2
      rw [hG_hat ξ]
      calc ‖∫ ζ : E, (σ_t ξ - σ_t ζ) * (Complex.I * (ζ i : ℂ)) *
              FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
              FourierSobolev.fourierHat (fun x' => F₀ (x', r)) ζ ∂μ‖ₑ
          ≤ ∫⁻ ζ : E, ‖(σ_t ξ - σ_t ζ) * (Complex.I * (ζ i : ℂ)) *
              FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ) *
              FourierSobolev.fourierHat (fun x' => F₀ (x', r)) ζ‖ₑ ∂μ :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ ζ : E, F_ker (ξ - ζ) * G_F₀ ζ ∂μ := by
            refine lintegral_mono fun ζ => ?_
            have hG_ζ : G_F₀ ζ = ‖σ_t ζ‖ₑ * ‖FourierSobolev.fourierHat (fun x' => F₀ (x', r)) ζ‖ₑ := by
              dsimp [G_F₀, TF₀_sch]
              rw [fourierHat_slice_tangentialMultCLM hσt_tg F₀ r ζ, enorm_mul]
            have hpt_en : ‖(σ_t ξ - σ_t ζ) * (Complex.I * (ζ i : ℂ))‖ₑ ≤
                ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2)) *
                  ‖σ_t ζ‖ₑ := by
              rw [← ofReal_norm, ← ofReal_norm,
                ← ENNReal.ofReal_mul (by dsimp [K_sym]; positivity)]
              exact ENNReal.ofReal_le_ofReal (hpt_ker ξ ζ)
            rw [hG_ζ, enorm_mul, enorm_mul]
            dsimp [F_ker]
            calc ‖(σ_t ξ - σ_t ζ) * (Complex.I * (ζ i : ℂ))‖ₑ *
                  ‖FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ)‖ₑ *
                  ‖FourierSobolev.fourierHat (fun x' => F₀ (x', r)) ζ‖ₑ
                ≤ (ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * (1 + ‖ξ - ζ‖ ^ 2) ^ (M_exp / 2)) *
                    ‖σ_t ζ‖ₑ) *
                  ‖FourierSobolev.fourierHat (fun x' => a (x', r)) (ξ - ζ)‖ₑ *
                  ‖FourierSobolev.fourierHat (fun x' => F₀ (x', r)) ζ‖ₑ := by gcongr
              _ = _ := by ring
    have hF_L1 : (∫⁻ η : E, F_ker η ∂μ) ≤ ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * Ca) := by
      have hF_eq : F_ker = fun η => ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp) *
          (ENNReal.ofReal ((1 + ‖η‖ ^ 2) ^ (M_exp / 2)) *
            ‖FourierSobolev.fourierHat (fun x' => a (x', r)) η‖ₑ) := by
        ext η; dsimp [F_ker]; rw [ENNReal.ofReal_mul (by dsimp [K_sym]; positivity), mul_assoc]
      rw [hF_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_of_nonneg_left (hCa r).2 zero_le).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by dsimp [K_sym]; positivity)]
    calc ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => G_sch (x', r)) ξ‖ₑ ^ 2 ∂μ
        ≤ ∫⁻ ξ : E, (∫⁻ ζ : E, F_ker (ξ - ζ) * G_F₀ ζ ∂μ) ^ 2 ∂μ := lintegral_mono h_pt_slice
      _ ≤ (∫⁻ η : E, F_ker η ∂μ) ^ 2 * ∫⁻ ζ : E, G_F₀ ζ ^ 2 ∂μ :=
          FourierSobolev.lintegral_convolution_sq_le hF_meas hG_meas
      _ ≤ (ENNReal.ofReal (K_sym * (2 : ℝ) ^ p_exp * Ca)) ^ 2 * ∫⁻ ζ : E, G_F₀ ζ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_right (by gcongr) zero_le
      _ = ENNReal.ofReal C *
            ∫⁻ ξ : E, ‖FourierSobolev.fourierHat (fun x' => TF₀_sch (x', r)) ξ‖ₑ ^ 2 ∂μ := by
          rw [← ENNReal.ofReal_pow (by dsimp [K_sym]; positivity)]
  have hG_aem : AEMeasurable (fun y : C87.ChartSpace n => ‖G_sch y‖ₑ ^ 2)
      ((volume : Measure E).prod ((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ)))) := by
    rw [← volume_restrict_halfSpaceOpen]
    exact G_sch.continuous.measurable.enorm.pow_const 2 |>.aemeasurable
  have hTF_aem : AEMeasurable (fun y : C87.ChartSpace n => ‖TF₀_sch y‖ₑ ^ 2)
      ((volume : Measure E).prod ((volume : Measure ℝ).restrict (Set.Iio (0 : ℝ)))) := by
    rw [← volume_restrict_halfSpaceOpen]
    exact TF₀_sch.continuous.measurable.enorm.pow_const 2 |>.aemeasurable
  calc ∫⁻ y in H, ‖a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y‖ₑ ^ 2 ∂volume
      = ∫⁻ y in H, ‖G_sch y‖ₑ ^ 2 ∂volume := by
        refine lintegral_congr fun y => ?_; rw [hG_norm y]
    _ = ∫⁻ r : ℝ in Set.Iio (0 : ℝ), ∫⁻ x' : E, ‖G_sch (x', r)‖ₑ ^ 2 ∂volume ∂volume := by
        rw [volume_restrict_halfSpaceOpen, lintegral_prod_symm _ hG_aem]
    _ ≤ ∫⁻ r : ℝ in Set.Iio (0 : ℝ),
          ENNReal.ofReal C * ∫⁻ x' : E, ‖TF₀_sch (x', r)‖ₑ ^ 2 ∂volume ∂volume :=
        lintegral_mono h_slice_bound
    _ = ENNReal.ofReal C * ∫⁻ y in H, ‖TF₀_sch y‖ₑ ^ 2 ∂volume := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          volume_restrict_halfSpaceOpen, ← lintegral_prod_symm _ hTF_aem]
    _ = ENNReal.ofReal C * ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m F₀ y‖ₑ ^ 2 ∂volume := by
        congr 1; refine lintegral_congr fun y => ?_; rw [hTF₀_eq y]

private lemma lintegral_tanBesselL2_mul_bound {n : ℕ} (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {δ : ℝ} (hδ : 0 < δ) {ψ v : C87.ChartSpace n → ℂ} {Mψ Cψ : ℝ}
    (hMψ_nn : 0 ≤ Mψ) (hMψ : ∀ y, ‖ψ y‖ ≤ Mψ) (hCψ_nn : 0 ≤ Cψ)
    (hv : MemLp v 2 (volume.restrict (C83.W9.HalfSpaceOpen n)))
    (hCψ : ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖ψ y * TangentialBesselOp.tanBesselL2 t δ m v y -
        TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * v z) y‖ₑ ^ 2 ≤
        ENNReal.ofReal Cψ *
          ((∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m v y‖ₑ ^ 2) +
           (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖v y‖ₑ ^ 2))) :
    ∫⁻ y in C83.W9.HalfSpaceOpen n,
      ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * v z) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (Mψ ^ 2 + Cψ)) *
        ((∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) +
         (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖v y‖ₑ ^ 2)) := by
  let H := C83.W9.HalfSpaceOpen n
  have h_pt : ∀ y : C87.ChartSpace n,
      ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * v z) y‖ₑ ^ 2 ≤
        2 * (ENNReal.ofReal (Mψ ^ 2) * ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2 +
          ‖ψ y * TangentialBesselOp.tanBesselL2 t δ m v y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * v z) y‖ₑ ^ 2) := fun y =>
    enorm_mul_approx_sq_le hMψ_nn _ _ _ (hMψ y)
  have h_mono := lintegral_tanBesselL2_le_of_le (by linarith : t - 1 ≤ t) m hm hδ hv
  have hT_aem : AEMeasurable (fun y => ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2)
      (volume.restrict H) :=
    (tanBesselL2_memLp_halfSpace t m hm hδ hv).aestronglyMeasurable.enorm.pow_const 2
  have hC_en : ENNReal.ofReal (2 * (Mψ ^ 2 + Cψ)) =
      2 * (ENNReal.ofReal (Mψ ^ 2) + ENNReal.ofReal Cψ) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) hCψ_nn]
    norm_num
  calc ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * v z) y‖ₑ ^ 2
      ≤ ∫⁻ y in H, 2 * (ENNReal.ofReal (Mψ ^ 2) * ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2 +
          ‖ψ y * TangentialBesselOp.tanBesselL2 t δ m v y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * v z) y‖ₑ ^ 2) :=
        lintegral_mono h_pt
    _ = 2 * (ENNReal.ofReal (Mψ ^ 2) * (∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) +
          (∫⁻ y in H, ‖ψ y * TangentialBesselOp.tanBesselL2 t δ m v y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => ψ z * v z) y‖ₑ ^ 2)) :=
        lintegral_two_mul_add hT_aem _ ENNReal.ofReal_ne_top
    _ ≤ 2 * (ENNReal.ofReal (Mψ ^ 2) * ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) +
            (∫⁻ y in H, ‖v y‖ₑ ^ 2)) +
          ENNReal.ofReal Cψ * ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) +
            (∫⁻ y in H, ‖v y‖ₑ ^ 2))) := by
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left le_self_add zero_le) ?_) zero_le
        exact hCψ.trans (mul_le_mul_of_nonneg_left (add_le_add h_mono le_rfl) zero_le)
    _ = ENNReal.ofReal (2 * (Mψ ^ 2 + Cψ)) *
          ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
        rw [hC_en]; ring

private lemma tanBessel_coeff_commutator_part1 {n : ℕ}
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {a χ χ₁ : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ_eq : ∀ y ∈ tsupport χ, χ₁ y = 1) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ u : C87.ChartSpace n → ℂ,
        MemLp u 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        let T : (C87.ChartSpace n → ℂ) → (C87.ChartSpace n → ℂ) :=
          fun v y => χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y
        ∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖a y * T u y - T (fun z => a z * u z) y‖ₑ ^ 2 ≤
            ENNReal.ofReal C₁ *
              ((∫⁻ y in C83.W9.HalfSpaceOpen n,
                ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m (fun z => χ₁ z * u z) y‖ₑ ^ 2) +
               (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖χ₁ y * u y‖ₑ ^ 2)) := by
  let H := C83.W9.HalfSpaceOpen n
  have hm1 : t - 1 ≤ (2 * m : ℝ) := by linarith
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := hasCompactSupport_bounded hχ_cd.continuous hχ_cs
  obtain ⟨Mχ₁, _, hMχ₁⟩ := hasCompactSupport_bounded hχ₁_cd.continuous hχ₁_cs
  obtain ⟨Ca, hCa_nn, hCa⟩ := tanBessel_global_commutator_bound t m hm ha_cd ha_cs
  obtain ⟨Cχ_m1, hCχ_m1_nn, hCχ_m1⟩ := tanBessel_global_commutator_bound (t - 1) m hm1 hχ_cd hχ_cs
  let M_part1 : ℝ := 2 * (Mχ ^ 2 + Cχ_m1) + Mχ ^ 2
  have hM_part1_nn : 0 ≤ M_part1 := by dsimp [M_part1]; positivity
  let C₁ : ℝ := Mχ ^ 2 * Ca * M_part1
  refine ⟨C₁, mul_nonneg (mul_nonneg (sq_nonneg _) hCa_nn) hM_part1_nn, fun {δ} hδ u hu => ?_⟩
  let v : C87.ChartSpace n → ℂ := fun z => χ₁ z * u z
  have hv_mem : MemLp v 2 (volume.restrict H) := by
    refine hu.of_le_mul (c := Mχ₁)
      (hχ₁_cd.continuous.aestronglyMeasurable.restrict.mul hu.aestronglyMeasurable) ?_
    filter_upwards with z; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMχ₁ z) (norm_nonneg _)
  have hχv_eq : ∀ z : C87.ChartSpace n, χ z * v z = χ z * u z := fun z => by
    by_cases hmem : z ∈ tsupport χ
    · dsimp [v]; rw [hχ_eq z hmem, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  have hχav_eq : ∀ z : C87.ChartSpace n, χ z * (a z * u z) = a z * (χ z * v z) := fun z => by
    rw [mul_left_comm, ← hχv_eq z]
  have hχv_mem : MemLp (fun z => χ z * v z) 2 (volume.restrict H) := by
    refine hv_mem.of_le_mul (c := Mχ)
      (hχ_cd.continuous.aestronglyMeasurable.restrict.mul hv_mem.aestronglyMeasurable) ?_
    filter_upwards with z; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMχ z) (norm_nonneg _)
  have h_eq_fn : ∀ y : C87.ChartSpace n,
      a y * (χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * u z) y) -
        χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * (a z * u z)) y =
        χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y -
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * (χ z * v z)) y) := by
    intro y
    have h1 : (fun z => χ z * u z) = fun z => χ z * v z := funext fun z => (hχv_eq z).symm
    have h2 : (fun z => χ z * (a z * u z)) = fun z => a z * (χ z * v z) := funext hχav_eq
    rw [h1, h2]; ring
  have h_comm_a := hCa hδ (fun z => χ z * v z) hχv_mem
  have h_Tm1_χv := lintegral_tanBesselL2_mul_bound (t - 1) m hm1 hδ hMχ_nn hMχ hCχ_m1_nn hv_mem
    (hCχ_m1 hδ v hv_mem)
  have h_χv_L2 : ∫⁻ y in H, ‖χ y * v y‖ₑ ^ 2 ≤ ENNReal.ofReal (Mχ ^ 2) * ∫⁻ y in H, ‖v y‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun y => enorm_mul_sq_le_of_norm_le hMχ_nn (hMχ y)
  have hM_en : ENNReal.ofReal M_part1 =
      ENNReal.ofReal (2 * (Mχ ^ 2 + Cχ_m1)) + ENNReal.ofReal (Mχ ^ 2) := by
    dsimp [M_part1]
    exact ENNReal.ofReal_add (mul_nonneg zero_le_two (add_nonneg (sq_nonneg _) hCχ_m1_nn)) (sq_nonneg _)
  calc ∫⁻ y in H, ‖a y * (χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * u z) y) -
        χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * (a z * u z)) y‖ₑ ^ 2
      = ∫⁻ y in H, ‖χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y -
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * (χ z * v z)) y)‖ₑ ^ 2 :=
        lintegral_congr fun y => by rw [h_eq_fn y]
    _ ≤ ENNReal.ofReal (Mχ ^ 2) * ∫⁻ y in H, ‖a y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y -
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * (χ z * v z)) y‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        exact lintegral_mono fun y => enorm_mul_sq_le_of_norm_le hMχ_nn (hMχ y)
    _ ≤ ENNReal.ofReal (Mχ ^ 2) * (ENNReal.ofReal Ca *
          ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m (fun z => χ z * v z) y‖ₑ ^ 2) +
           (∫⁻ y in H, ‖χ y * v y‖ₑ ^ 2))) := mul_le_mul_of_nonneg_left h_comm_a zero_le
    _ ≤ ENNReal.ofReal (Mχ ^ 2 * Ca) * (ENNReal.ofReal M_part1 *
          ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2))) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        calc (∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m (fun z => χ z * v z) y‖ₑ ^ 2) +
              (∫⁻ y in H, ‖χ y * v y‖ₑ ^ 2)
            ≤ ENNReal.ofReal (2 * (Mχ ^ 2 + Cχ_m1)) *
                ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) +
              ENNReal.ofReal (Mχ ^ 2) *
                ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) :=
              add_le_add h_Tm1_χv (h_χv_L2.trans (mul_le_mul_of_nonneg_left le_add_self zero_le))
          _ = ENNReal.ofReal M_part1 *
                ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
              rw [hM_en]; ring
    _ = ENNReal.ofReal C₁ *
          ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
        dsimp [C₁]; rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hCa_nn)]

private lemma tanBessel_coeff_commutator_part2_i {n : ℕ}
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {a χ χ₁ : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ_eq : ∀ y ∈ tsupport χ, χ₁ y = 1)
    (i : Fin (2 * n - 1)) :
    ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ (u : C87.ChartSpace n → ℂ), MemLp u 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ∀ {V : Set (C87.ChartSpace n)},
        IsOpen V → tsupport χ ⊆ V → C83.W9.SmoothOnHalfSpaceW9 V u →
        let Di : (C87.ChartSpace n → ℂ) → C87.ChartSpace n → ℂ :=
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
        let T : (C87.ChartSpace n → ℂ) → (C87.ChartSpace n → ℂ) :=
          fun v y => χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖a y * Di (T u) y - T (fun z => a z * Di u z) y‖ₑ ^ 2 ≤
          ENNReal.ofReal Ci *
            ((∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => χ₁ z * u z) y‖ₑ ^ 2) +
             (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖χ₁ y * u y‖ₑ ^ 2)) := by
  let H := C83.W9.HalfSpaceOpen n
  have halfSpace_neg : ∀ {z : C87.ChartSpace n}, z ∈ H → z.2 < 0 := fun hz => by
    simpa [H, halfSpaceOpen_eq] using hz
  obtain ⟨Ma, hMa_nn, hMa⟩ := hasCompactSupport_bounded ha_cd.continuous ha_cs
  obtain ⟨Mχ, hMχ_nn, hMχ⟩ := hasCompactSupport_bounded hχ_cd.continuous hχ_cs
  obtain ⟨Mχ₁, _, hMχ₁⟩ := hasCompactSupport_bounded hχ₁_cd.continuous hχ₁_cs
  obtain ⟨Cχ_t, hCχ_t_nn, hCχ_t⟩ := tanBessel_global_commutator_bound t m hm hχ_cd hχ_cs
  obtain ⟨Cdiff, hCdiff_nn, hCdiff⟩ := tanBesselL2_comm_lineDeriv_bound t m ha_cd ha_cs
  let C_tχ : ℝ := 2 * (Mχ ^ 2 + Cχ_t)
  let Di : (C87.ChartSpace n → ℂ) → C87.ChartSpace n → ℂ :=
    C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
  let ei : C87.ChartSpace n := (EuclideanSpace.single i (1 : ℝ), (0 : ℝ))
  have hDi_eq : ∀ g : C87.ChartSpace n → ℂ, Di g = dirDeriv ei g := fun g => by
    ext y
    dsimp [Di, C87.partialChart, dirDeriv, C87.chartBasisVec]
    simp only [i.isLt, ↓reduceIte]
    rfl
  have hDiχ_cd : ContDiff ℝ ∞ (Di χ) := by
    rw [hDi_eq]; exact contDiff_dirDeriv ei hχ_cd
  have hDiχ_tsupp : tsupport (Di χ) ⊆ tsupport χ := by
    rw [hDi_eq]
    simpa using tsupport_dirDeriv_iterate_subset ei 1 (a := χ)
  have hDiχ_cs : HasCompactSupport (Di χ) :=
    hχ_cs.of_isClosed_subset (isClosed_tsupport _) hDiχ_tsupp
  obtain ⟨MDiχ, hMDiχ_nn, hMDiχ⟩ := hasCompactSupport_bounded hDiχ_cd.continuous hDiχ_cs
  let b : C87.ChartSpace n → ℂ := fun y => a y * Di χ y
  have hb_cd : ContDiff ℝ ∞ b := ha_cd.mul hDiχ_cd
  have hb_cs : HasCompactSupport b := hDiχ_cs.mul_left
  obtain ⟨Mb, hMb_nn, hMb⟩ := hasCompactSupport_bounded hb_cd.continuous hb_cs
  obtain ⟨Cb, hCb_nn, hCb⟩ := tanBessel_global_commutator_bound t m hm hb_cd hb_cs
  let Ci : ℝ := 3 * ((Ma ^ 2 * MDiχ ^ 2 + Mχ ^ 2 * Cdiff) * C_tχ +
    Mχ ^ 2 * (2 * Mb ^ 2 + 2 * Cb))
  have hCi_nn : 0 ≤ Ci := by dsimp [Ci, C_tχ]; positivity
  refine ⟨Ci, hCi_nn, fun {δ} hδ u hu {V} hV hχV hu_sm => ?_⟩
  let v : C87.ChartSpace n → ℂ := fun z => χ₁ z * u z
  have hv_mem : MemLp v 2 (volume.restrict H) := by
    refine hu.of_le_mul (c := Mχ₁)
      (hχ₁_cd.continuous.aestronglyMeasurable.restrict.mul hu.aestronglyMeasurable) ?_
    filter_upwards with z; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMχ₁ z) (norm_nonneg _)
  have hχv_eq : ∀ z : C87.ChartSpace n, χ z * v z = χ z * u z := fun z => by
    by_cases hmem : z ∈ tsupport χ
    · dsimp [v]; rw [hχ_eq z hmem, one_mul]
    · simp [image_eq_zero_of_notMem_tsupport hmem]
  have hDiχv_eq : ∀ z : C87.ChartSpace n, Di χ z * v z = Di χ z * u z := fun z => by
    by_cases hmem : z ∈ tsupport χ
    · dsimp [v]; rw [hχ_eq z hmem, one_mul]
    · have hnot : z ∉ tsupport (Di χ) := fun h => hmem (hDiχ_tsupp h)
      simp [image_eq_zero_of_notMem_tsupport hnot]
  have hχv_mem : MemLp (fun z => χ z * v z) 2 (volume.restrict H) := by
    refine hv_mem.of_le_mul (c := Mχ)
      (hχ_cd.continuous.aestronglyMeasurable.restrict.mul hv_mem.aestronglyMeasurable) ?_
    filter_upwards with z; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMχ z) (norm_nonneg _)
  obtain ⟨F₀, hF₀_eq⟩ := smoothHalfSpace_mul_cutoff_seeley hV hu_sm hχ_cd hχ_cs hχV
  have hF₀_eq_H : Set.EqOn (F₀ : C87.ChartSpace n → ℂ) (fun z => χ z * v z) H := fun z hz => by
    rw [hF₀_eq z (halfSpace_neg hz).le]
    exact (hχv_eq z).symm
  let DiF₀ : 𝓢(C87.ChartSpace n, ℂ) := LineDeriv.lineDerivOp ei F₀
  let σ_t := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) t δ m
  have hσt_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) t hδ.le m
  let TF₀_sch : 𝓢(C87.ChartSpace n, ℂ) := TangentialMultiplier.tangentialMultCLM σ_t F₀
  have hTu_eq_H : ∀ y ∈ H,
      (fun v y => χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y) u y =
        χ y * TF₀_sch y := by
    intro y hy
    have hF₀_u : Set.EqOn (fun z => χ z * u z) (F₀ : C87.ChartSpace n → ℂ) H :=
      fun z hz => (hF₀_eq z (halfSpace_neg hz).le).symm
    have hT := tanBesselL2_congr_halfSpace t δ m hF₀_u hy
    dsimp only
    rw [hT, tanBesselL2_schwartz_eq t hδ.le m F₀ y]
  have hDiTu_eq : ∀ y ∈ H,
      Di (fun y => χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * u z) y) y =
        Di χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y +
          χ y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y := by
    intro y hy
    have hH_open : IsOpen H := isOpen_Iio.preimage continuous_snd
    have hev : (fun z => χ z * TangentialBesselOp.tanBesselL2 t δ m (fun w => χ w * u w) z) =ᶠ[𝓝 y]
        fun z => χ z * TF₀_sch z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨H, hH_open.mem_nhds hy, hTu_eq_H⟩
    have hfd1 : fderiv ℝ (fun z => χ z * TangentialBesselOp.tanBesselL2 t δ m (fun w => χ w * u w) z) y =
        fderiv ℝ (fun z => χ z * TF₀_sch z) y := hev.fderiv_eq
    have hfd2 : fderiv ℝ (fun z => χ z * TF₀_sch z) y =
        χ y • fderiv ℝ (TF₀_sch : C87.ChartSpace n → ℂ) y +
          TF₀_sch y • fderiv ℝ χ y :=
      fderiv_mul (hχ_cd.differentiable (by simp) y) ((TF₀_sch.smooth 1).differentiable (by simp) y)
    have h_mul : Di (fun z => χ z * TangentialBesselOp.tanBesselL2 t δ m (fun w => χ w * u w) z) y =
        Di χ y * TF₀_sch y + χ y * fderiv ℝ (TF₀_sch : C87.ChartSpace n → ℂ) y ei := by
      rw [hDi_eq, hDi_eq]
      dsimp [dirDeriv]
      rw [hfd1, hfd2]
      simp [smul_eq_mul]
      ring
    have h_tf : TF₀_sch y = TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y := by
      have hy_T := tanBesselL2_congr_halfSpace t δ m hF₀_eq_H hy
      rw [← tanBesselL2_schwartz_eq t hδ.le m F₀ y, hy_T]
    have h_dif : fderiv ℝ (TF₀_sch : C87.ChartSpace n → ℂ) y ei =
        TangentialBesselOp.tanBesselL2 t δ m DiF₀ y := by
      have h_eq_fn : (TF₀_sch : C87.ChartSpace n → ℂ) =
          TangentialMultiplier.tangentialMultFn σ_t (F₀ : C87.ChartSpace n → ℂ) := by
        ext z; exact TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn hσt_tg F₀ z
      rw [h_eq_fn, TangentialMultiplier.fderiv_tangentialMultFn_apply hσt_tg F₀ y ei]
      have h_df_eq : (fun z => (fderiv ℝ (F₀ : C87.ChartSpace n → ℂ) z) ei) = (DiF₀ : C87.ChartSpace n → ℂ) := by
        ext z
        dsimp [DiF₀]
        rw [SchwartzMap.lineDerivOp_apply, ((F₀.smooth 1).differentiable (by simp) z).lineDeriv_eq_fderiv]
      rw [h_df_eq, ← TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn hσt_tg DiF₀ y,
        ← tanBesselL2_schwartz_eq t hδ.le m DiF₀ y]
    rw [h_mul, h_tf, h_dif]
  have hDiF₀_H : ∀ z ∈ H, DiF₀ z = χ z * Di u z + Di χ z * u z := by
    intro z hz
    have hH_open : IsOpen H := isOpen_Iio.preimage continuous_snd
    have hev : (F₀ : C87.ChartSpace n → ℂ) =ᶠ[𝓝 z] fun w => χ w * u w :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨H, hH_open.mem_nhds hz, fun w hw => hF₀_eq w (halfSpace_neg hw).le⟩
    have hfd : fderiv ℝ (F₀ : C87.ChartSpace n → ℂ) z = fderiv ℝ (fun w => χ w * u w) z := hev.fderiv_eq
    dsimp [DiF₀]
    rw [SchwartzMap.lineDerivOp_apply, ((F₀.smooth 1).differentiable (by simp) z).lineDeriv_eq_fderiv, hfd]
    by_cases hzV : z ∈ V
    · have hzI : z ∈ V ∩ C87.halfSpaceOpen (2 * n - 1) := ⟨hzV, halfSpace_neg hz⟩
      have hu_da : DifferentiableAt ℝ u z :=
        ((hu_sm 1).1.differentiableOn (by simp)).differentiableAt
          ((hV.inter (isOpen_Iio.preimage continuous_snd)).mem_nhds hzI)
      have hmul : fderiv ℝ (fun w => χ w * u w) z =
          χ z • fderiv ℝ u z + u z • fderiv ℝ χ z :=
        fderiv_mul (hχ_cd.differentiable (by simp) z) hu_da
      rw [hmul, hDi_eq, hDi_eq]
      simp [dirDeriv, smul_eq_mul]
      ring
    · have hzW : z ∉ tsupport χ := fun h => hzV (hχV h)
      have hev0 : (fun w => χ w * u w) =ᶠ[𝓝 z] 0 :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨(tsupport χ)ᶜ, (isClosed_tsupport χ).isOpen_compl.mem_nhds hzW,
            fun w hw => by simp [image_eq_zero_of_notMem_tsupport hw]⟩
      have hfd0 : fderiv ℝ (fun w => χ w * u w) z = 0 := by rw [hev0.fderiv_eq]; simp
      have hnot : z ∉ tsupport (Di χ) := fun h => hzW (hDiχ_tsupp h)
      rw [hfd0]
      simp [image_eq_zero_of_notMem_tsupport hzW, image_eq_zero_of_notMem_tsupport hnot]
  have h_arg_eq : ∀ z ∈ H, χ z * (a z * Di u z) = a z * DiF₀ z - b z * v z := by
    intro z hz
    have := hDiF₀_H z hz
    dsimp [b]
    rw [← hDiχv_eq z] at this
    calc χ z * (a z * Di u z)
        = a z * (χ z * Di u z) := by ring
      _ = a z * (DiF₀ z - Di χ z * v z) := by rw [this]; ring
      _ = a z * DiF₀ z - a z * Di χ z * v z := by ring
  have haDiF₀_mem : MemLp (fun z => a z * DiF₀ z) 2 (volume.restrict H) := by
    have hDiF₀_H := (schwartz_chart_memLp DiF₀).restrict H
    refine hDiF₀_H.of_le_mul (c := Ma)
      (ha_cd.continuous.aestronglyMeasurable.restrict.mul hDiF₀_H.aestronglyMeasurable) ?_
    filter_upwards with z; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMa z) (norm_nonneg _)
  have hbv_mem : MemLp (fun z => b z * v z) 2 (volume.restrict H) := by
    refine hv_mem.of_le_mul (c := Mb)
      (hb_cd.continuous.aestronglyMeasurable.restrict.mul hv_mem.aestronglyMeasurable) ?_
    filter_upwards with z; rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMb z) (norm_nonneg _)
  have hT_sub_ae : (fun y => TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * (a z * Di u z)) y) =ᵐ[volume.restrict H]
      fun y => TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y -
        TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y := by
    have h_cong : ∀ y ∈ H,
        TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * (a z * Di u z)) y =
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z - b z * v z) y :=
      fun y hy => tanBesselL2_congr_halfSpace t δ m h_arg_eq hy
    have h1 : (fun y => TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * (a z * Di u z)) y) =ᵐ[volume.restrict H]
        fun y => TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z - b z * v z) y :=
      ae_restrict_of_forall_mem (measurableSet_halfSpaceOpen n) h_cong
    exact h1.trans (tanBesselL2_sub_halfSpace t m hm hδ haDiF₀_mem hbv_mem)
  have h_split_ae : ∀ᵐ y ∂(volume.restrict H),
      ‖a y * Di (fun y => χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * u z) y) y -
        χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * (a z * Di u z)) y‖ₑ ^ 2 ≤
      3 * (‖(a y * Di χ y) * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2 +
        ‖χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y)‖ₑ ^ 2 +
        ‖χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y‖ₑ ^ 2) := by
    filter_upwards [ae_restrict_mem (measurableSet_halfSpaceOpen n), hT_sub_ae] with y hy hy_sub
    rw [hDiTu_eq y hy, hy_sub]
    have hid : a y * (Di χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y +
          χ y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y) -
          χ y * (TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y) =
        (a y * Di χ y) * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y +
          χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y) +
          χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y := by ring
    rw [hid]
    exact enorm_add3_sq_le _ _ _
  have h_Tχv_bound := lintegral_tanBesselL2_mul_bound t m hm hδ hMχ_nn hMχ hCχ_t_nn hv_mem
    (hCχ_t hδ v hv_mem)
  have h_term1_bound : ∫⁻ y in H, ‖(a y * Di χ y) * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (Ma ^ 2 * MDiχ ^ 2 * C_tχ) *
        ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
    have h_pt : ∀ y : C87.ChartSpace n,
        ‖(a y * Di χ y) * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2 ≤
          ENNReal.ofReal (Ma ^ 2 * MDiχ ^ 2) * ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2 := by
      intro y
      refine (enorm_mul_sq_le_of_norm_le (mul_nonneg hMa_nn hMDiχ_nn) ?_).trans_eq (by rw [mul_pow])
      rw [norm_mul]
      exact mul_le_mul (hMa y) (hMDiχ y) (norm_nonneg _) hMa_nn
    calc ∫⁻ y in H, ‖(a y * Di χ y) * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2
        ≤ ENNReal.ofReal (Ma ^ 2 * MDiχ ^ 2) *
            ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2 := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono h_pt
      _ ≤ ENNReal.ofReal (Ma ^ 2 * MDiχ ^ 2) * (ENNReal.ofReal C_tχ *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2))) :=
          mul_le_mul_of_nonneg_left h_Tχv_bound zero_le
      _ = ENNReal.ofReal (Ma ^ 2 * MDiχ ^ 2 * C_tχ) *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  have h_TF₀_eq_H : ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m F₀ y‖ₑ ^ 2 =
      ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2 := by
    refine setLIntegral_congr_fun (measurableSet_halfSpaceOpen n) (fun y hy => ?_)
    rw [tanBesselL2_congr_halfSpace t δ m hF₀_eq_H hy]
  have h_term2_bound : ∫⁻ y in H, ‖χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y)‖ₑ ^ 2 ≤
      ENNReal.ofReal (Mχ ^ 2 * Cdiff * C_tχ) *
        ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
    have h_pt : ∀ y : C87.ChartSpace n,
        ‖χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y)‖ₑ ^ 2 ≤
          ENNReal.ofReal (Mχ ^ 2) * ‖a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y‖ₑ ^ 2 := fun y =>
      enorm_mul_sq_le_of_norm_le hMχ_nn (hMχ y)
    calc ∫⁻ y in H, ‖χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y)‖ₑ ^ 2
        ≤ ENNReal.ofReal (Mχ ^ 2) * ∫⁻ y in H, ‖a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y‖ₑ ^ 2 := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono h_pt
      _ ≤ ENNReal.ofReal (Mχ ^ 2) * (ENNReal.ofReal Cdiff *
            ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m F₀ y‖ₑ ^ 2) :=
          mul_le_mul_of_nonneg_left (hCdiff hδ i F₀) zero_le
      _ = ENNReal.ofReal (Mχ ^ 2 * Cdiff) *
            ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2 := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), h_TF₀_eq_H]
      _ ≤ ENNReal.ofReal (Mχ ^ 2 * Cdiff) * (ENNReal.ofReal C_tχ *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2))) :=
          mul_le_mul_of_nonneg_left h_Tχv_bound zero_le
      _ = ENNReal.ofReal (Mχ ^ 2 * Cdiff * C_tχ) *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hCdiff_nn)]
  have h_term3_bound : ∫⁻ y in H, ‖χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y‖ₑ ^ 2 ≤
      ENNReal.ofReal (Mχ ^ 2 * (2 * Mb ^ 2 + 2 * Cb)) *
        ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
    have h_bv_le := lintegral_tanBesselL2_mul_bound t m hm hδ hMb_nn hMb hCb_nn hv_mem (hCb hδ v hv_mem)
    calc ∫⁻ y in H, ‖χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y‖ₑ ^ 2
        ≤ ENNReal.ofReal (Mχ ^ 2) *
            ∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y‖ₑ ^ 2 := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_mono fun y => enorm_mul_sq_le_of_norm_le hMχ_nn (hMχ y)
      _ ≤ ENNReal.ofReal (Mχ ^ 2) * (ENNReal.ofReal (2 * (Mb ^ 2 + Cb)) *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2))) :=
          mul_le_mul_of_nonneg_left h_bv_le zero_le
      _ = ENNReal.ofReal (Mχ ^ 2 * (2 * Mb ^ 2 + 2 * Cb)) *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _)]
          congr 2; ring
  have haDiχTu_aem : AEMeasurable (fun y =>
      ‖(a y * Di χ y) * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2) (volume.restrict H) :=
    ((hb_cd.continuous.aestronglyMeasurable.restrict.mul
      (tanBesselL2_memLp_halfSpace t m hm hδ hχv_mem).aestronglyMeasurable).enorm.pow_const 2)
  have hχcomm_aem : AEMeasurable (fun y =>
      ‖χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
        TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y)‖ₑ ^ 2) (volume.restrict H) := by
    have h1 : MemLp DiF₀ 2 (volume.restrict H) := (schwartz_chart_memLp DiF₀).restrict H
    have h2 := tanBesselL2_memLp_halfSpace t m hm hδ h1
    have h4 := tanBesselL2_memLp_halfSpace t m hm hδ haDiF₀_mem
    have haesm : AEStronglyMeasurable (fun y => χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
          TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y)) (volume.restrict H) :=
      hχ_cd.continuous.aestronglyMeasurable.restrict.mul
        ((ha_cd.continuous.aestronglyMeasurable.restrict.mul h2.aestronglyMeasurable).sub
          h4.aestronglyMeasurable)
    exact haesm.enorm.pow_const 2
  have hCi_en : ENNReal.ofReal Ci = 3 * (ENNReal.ofReal (Ma ^ 2 * MDiχ ^ 2 * C_tχ) +
      ENNReal.ofReal (Mχ ^ 2 * Cdiff * C_tχ) + ENNReal.ofReal (Mχ ^ 2 * (2 * Mb ^ 2 + 2 * Cb))) := by
    dsimp [Ci]
    have h1nn : 0 ≤ Ma ^ 2 * MDiχ ^ 2 * C_tχ := by dsimp [C_tχ]; positivity
    have h2nn : 0 ≤ Mχ ^ 2 * Cdiff * C_tχ := by dsimp [C_tχ]; positivity
    have h3nn : 0 ≤ Mχ ^ 2 * (2 * Mb ^ 2 + 2 * Cb) := by positivity
    rw [show (Ma ^ 2 * MDiχ ^ 2 + Mχ ^ 2 * Cdiff) * C_tχ + Mχ ^ 2 * (2 * Mb ^ 2 + 2 * Cb) =
        Ma ^ 2 * MDiχ ^ 2 * C_tχ + Mχ ^ 2 * Cdiff * C_tχ + Mχ ^ 2 * (2 * Mb ^ 2 + 2 * Cb) by ring,
      ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (add_nonneg h1nn h2nn) h3nn,
      ENNReal.ofReal_add h1nn h2nn]
    norm_num
  calc ∫⁻ y in H, ‖a y * Di (fun y => χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * u z) y) y -
        χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * (a z * Di u z)) y‖ₑ ^ 2
      ≤ ∫⁻ y in H, 3 * (‖(a y * Di χ y) * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2 +
          ‖χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y)‖ₑ ^ 2 +
          ‖χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y‖ₑ ^ 2) :=
        lintegral_mono_ae h_split_ae
    _ = 3 * ((∫⁻ y in H, ‖(a y * Di χ y) * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y‖ₑ ^ 2) +
          (∫⁻ y in H, ‖χ y * (a y * TangentialBesselOp.tanBesselL2 t δ m DiF₀ y -
            TangentialBesselOp.tanBesselL2 t δ m (fun z => a z * DiF₀ z) y)‖ₑ ^ 2) +
          (∫⁻ y in H, ‖χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => b z * v z) y‖ₑ ^ 2)) :=
        lintegral_three_mul_add3 haDiχTu_aem hχcomm_aem
    _ ≤ 3 * (ENNReal.ofReal (Ma ^ 2 * MDiχ ^ 2 * C_tχ) *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) +
          ENNReal.ofReal (Mχ ^ 2 * Cdiff * C_tχ) *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) +
          ENNReal.ofReal (Mχ ^ 2 * (2 * Mb ^ 2 + 2 * Cb)) *
            ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add h_term1_bound h_term2_bound) h_term3_bound) zero_le
    _ = ENNReal.ofReal Ci *
          ((∫⁻ y in H, ‖TangentialBesselOp.tanBesselL2 t δ m v y‖ₑ ^ 2) + (∫⁻ y in H, ‖v y‖ₑ ^ 2)) := by
        rw [hCi_en]; ring

end CoeffCommutator

/-- **Exit theorem (`pf-p10-kn-commutatorSymbol`)**: uniform-in-`δ > 0` `L²(HalfSpaceOpen n)`
bounds for the localized commutator `[a, χ · Λ_tan^{t, δ, m} · χ]` and tangential-derivative
commutator `[a ∂_{x'_i}, χ · Λ_tan^{t, δ, m} · χ]`, bounded by `Λ_tan^{t - 1, δ, m}` (resp.
`Λ_tan^{t, δ, m}`) applied to `χ₁ u` (`χ₁ = 1` on `tsupport χ`) plus a smoothing `L²` remainder. -/
theorem tanBessel_coeff_commutator_bound {n : ℕ}
    (t : ℝ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {a χ χ₁ : C87.ChartSpace n → ℂ}
    (ha_cd : ContDiff ℝ ∞ a) (ha_cs : HasCompactSupport a)
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁)
    (hχ_eq : ∀ y ∈ tsupport χ, χ₁ y = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ u : C87.ChartSpace n → ℂ,
        MeasureTheory.MemLp u 2 (MeasureTheory.volume.restrict (C83.W9.HalfSpaceOpen n)) →
        let T : (C87.ChartSpace n → ℂ) → (C87.ChartSpace n → ℂ) :=
          fun v y => χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y
        (∫⁻ y in C83.W9.HalfSpaceOpen n,
          ‖a y * T u y - T (fun z => a z * u z) y‖ₑ ^ 2 ≤
            ENNReal.ofReal C *
              ((∫⁻ y in C83.W9.HalfSpaceOpen n,
                ‖TangentialBesselOp.tanBesselL2 (t - 1) δ m (fun z => χ₁ z * u z) y‖ₑ ^ 2) +
               (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖χ₁ y * u y‖ₑ ^ 2))) ∧
        (∀ (i : Fin (2 * n - 1)) {V : Set (C87.ChartSpace n)},
          IsOpen V → tsupport χ ⊆ V → C83.W9.SmoothOnHalfSpaceW9 V u →
          let Di : (C87.ChartSpace n → ℂ) → C87.ChartSpace n → ℂ :=
            C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
          ∫⁻ y in C83.W9.HalfSpaceOpen n,
            ‖a y * Di (T u) y - T (fun z => a z * Di u z) y‖ₑ ^ 2 ≤
            ENNReal.ofReal C *
              ((∫⁻ y in C83.W9.HalfSpaceOpen n,
                ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => χ₁ z * u z) y‖ₑ ^ 2) +
               (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖χ₁ y * u y‖ₑ ^ 2))) := by
  obtain ⟨C₁, hC₁_nn, hpart1⟩ :=
    tanBessel_coeff_commutator_part1 t m hm ha_cd ha_cs hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ_eq
  have hpart2 : ∀ i : Fin (2 * n - 1), ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ (u : C87.ChartSpace n → ℂ), MemLp u 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ∀ {V : Set (C87.ChartSpace n)},
        IsOpen V → tsupport χ ⊆ V → C83.W9.SmoothOnHalfSpaceW9 V u →
        let Di : (C87.ChartSpace n → ℂ) → C87.ChartSpace n → ℂ :=
          C87.partialChart ⟨i.1, by have := i.isLt; omega⟩
        let T : (C87.ChartSpace n → ℂ) → (C87.ChartSpace n → ℂ) :=
          fun v y => χ y * TangentialBesselOp.tanBesselL2 t δ m (fun z => χ z * v z) y
        ∫⁻ y in C83.W9.HalfSpaceOpen n, ‖a y * Di (T u) y - T (fun z => a z * Di u z) y‖ₑ ^ 2 ≤
          ENNReal.ofReal Ci *
            ((∫⁻ y in C83.W9.HalfSpaceOpen n,
              ‖TangentialBesselOp.tanBesselL2 t δ m (fun z => χ₁ z * u z) y‖ₑ ^ 2) +
             (∫⁻ y in C83.W9.HalfSpaceOpen n, ‖χ₁ y * u y‖ₑ ^ 2)) :=
    fun i => tanBessel_coeff_commutator_part2_i t m hm ha_cd ha_cs hχ_cd hχ_cs hχ₁_cd hχ₁_cs hχ_eq i
  choose Ci_fn hCi_nn hCi_bd using hpart2
  let C : ℝ := C₁ + ∑ i : Fin (2 * n - 1), Ci_fn i
  have hC_nn : 0 ≤ C := add_nonneg hC₁_nn (Finset.sum_nonneg fun i _ => hCi_nn i)
  refine ⟨C, hC_nn, fun {δ} hδ u hu => ⟨?_, fun i {V} hV hχV hu_sm => ?_⟩⟩
  · have hC₁_le : C₁ ≤ C := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hCi_nn i)
    exact (hpart1 hδ u hu).trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hC₁_le) zero_le)
  · have hCi_le : Ci_fn i ≤ C := by
      have hsum : Ci_fn i ≤ ∑ j : Fin (2 * n - 1), Ci_fn j :=
        Finset.single_le_sum (fun j _ => hCi_nn j) (Finset.mem_univ i)
      linarith
    exact (hCi_bd i hδ u hu hV hχV hu_sm).trans
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hCi_le) zero_le)

end Catlin.Standard.FourierSobolev.KN.CommutatorSymbol

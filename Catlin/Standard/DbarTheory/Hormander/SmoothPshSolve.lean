import Catlin.Standard.DbarTheory.Hormander.PQSlice
import Catlin.Standard.DbarTheory.Hormander.WeightedMkh
import Catlin.Standard.Psh.W9Psh

/-!
# Catlin.Standard.DbarTheory.Hormander.SmoothPshSolve

Smooth bounded-domain Hörmander `∂̄` solvability via the weighted `∂̄` Hilbert complex
`weightedDbarHilbertComplex` and `WeightedMkh.weighted_mkh_ineq`:

* `WeightedL2 U ψ r`: Hilbert space of `L2Form n r` forms supported in `U` with inner product
  `WeightedMkh.weightedL2Inner U ψ`.
* `weightedDbarHilbertComplex`: `CConvexGromov.HilbertComplex` on `WeightedL2 U ψ` for bounded
  open `U` and `ψ` continuous on `closure U`, whose adjoint coincides with `IsWeightedDbarStar`
  (`mem_weightedDbar_adjoint_iff`).
* `hormander_smooth_bounded_zero_p`: `(0, q + 1)` weighted `L²` solvability for global `C²`
  plurisubharmonic weights on bounded smooth pseudoconvex `U`.
* `hormander_smooth_bounded`: full `(p, q + 1)` weighted `L²` solvability (target of
  `pf-p10-hormander-smoothSolve`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal InnerProductSpace Topology
open MeasureTheory Catlin

namespace Catlin.Standard.DbarTheory.Hormander.SmoothPshSolve

/-! ### Weighted `L²(U, e^{-ψ})` Hilbert space -/

/-- Elements of `CConvexGromov.L2Form n r` supported in `U`, equipped with the weighted `L²(U, e^{-ψ})`
inner product when `U` is measurable and bounded and `ψ` is continuous on `closure U`. -/
structure WeightedL2 {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ) : Type where
  val : CConvexGromov.L2Form n r
  supported : CConvexGromov.SupportedIn U val

@[ext]
theorem WeightedL2.ext {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → ℝ} {r : ℕ}
    {u v : WeightedL2 U ψ r} (h : u.val = v.val) : u = v := by
  cases u; cases v; congr

noncomputable instance {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ) :
    Zero (WeightedL2 U ψ r) :=
  ⟨⟨0, CConvexGromov.supportedIn_zero U⟩⟩

noncomputable instance {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ) :
    Add (WeightedL2 U ψ r) :=
  ⟨fun u v => ⟨u.val + v.val, u.supported.add v.supported⟩⟩

noncomputable instance {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ) :
    Neg (WeightedL2 U ψ r) :=
  ⟨fun u => ⟨-u.val, u.supported.neg⟩⟩

noncomputable instance {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ) :
    Sub (WeightedL2 U ψ r) :=
  ⟨fun u v => ⟨u.val - v.val, u.supported.sub v.supported⟩⟩

noncomputable instance {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ) :
    SMul ℂ (WeightedL2 U ψ r) :=
  ⟨fun c u => ⟨c • u.val, u.supported.smul c⟩⟩

noncomputable instance {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ) :
    AddCommGroup (WeightedL2 U ψ r) where
  nsmul := fun k u => ⟨(k : ℂ) • u.val, u.supported.smul (k : ℂ)⟩
  zsmul := fun k u => ⟨(k : ℂ) • u.val, u.supported.smul (k : ℂ)⟩
  nsmul_zero u := by ext1; change ((0 : ℕ) : ℂ) • u.val = 0; simp
  nsmul_succ k u := by
    ext1
    change (((k + 1 : ℕ) : ℂ) • u.val) = ((k : ℂ) • u.val) + u.val
    push_cast
    rw [add_smul, one_smul]
  zsmul_zero' u := by ext1; change ((0 : ℤ) : ℂ) • u.val = 0; simp
  zsmul_succ' k u := by
    ext1
    change (((Int.ofNat k.succ : ℤ) : ℂ) • u.val) = ((Int.ofNat k : ℤ) : ℂ) • u.val + u.val
    simp [Nat.cast_succ, add_smul]
  zsmul_neg' k u := by
    ext1
    change (((Int.negSucc k : ℤ) : ℂ) • u.val) = -(((↑k.succ : ℤ) : ℂ) • u.val)
    simp [Int.cast_negSucc]
    rw [← neg_smul]
    congr 1
    ring
  add_assoc u v w := by ext1; exact add_assoc u.val v.val w.val
  zero_add u := by ext1; exact zero_add u.val
  add_zero u := by ext1; exact add_zero u.val
  neg_add_cancel u := by ext1; exact neg_add_cancel u.val
  add_comm u v := by ext1; exact add_comm u.val v.val
  sub_eq_add_neg u v := by ext1; exact sub_eq_add_neg u.val v.val

noncomputable instance {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ) :
    Module ℂ (WeightedL2 U ψ r) where
  one_smul u := by ext1; exact one_smul ℂ u.val
  mul_smul c₁ c₂ u := by ext1; exact mul_smul c₁ c₂ u.val
  smul_zero c := by ext1; exact smul_zero c
  smul_add c u v := by ext1; exact smul_add c u.val v.val
  add_smul c₁ c₂ u := by ext1; exact add_smul c₁ c₂ u.val
  zero_smul u := by ext1; exact zero_smul ℂ u.val

@[simp] theorem WeightedL2.val_zero {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → ℝ} {r : ℕ} :
    (0 : WeightedL2 U ψ r).val = 0 := rfl

@[simp] theorem WeightedL2.val_add {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → ℝ} {r : ℕ}
    (u v : WeightedL2 U ψ r) : (u + v).val = u.val + v.val := rfl

@[simp] theorem WeightedL2.val_sub {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → ℝ} {r : ℕ}
    (u v : WeightedL2 U ψ r) : (u - v).val = u.val - v.val := rfl

@[simp] theorem WeightedL2.val_neg {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → ℝ} {r : ℕ}
    (u : WeightedL2 U ψ r) : (-u).val = -u.val := rfl

@[simp] theorem WeightedL2.val_smul {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → ℝ} {r : ℕ}
    (c : ℂ) (u : WeightedL2 U ψ r) : (c • u).val = c • u.val := rfl

section WeightedL2Space

variable {n : ℕ} (U : Set (Cn n)) (ψ : Cn n → ℝ) (r : ℕ)
  [hU_meas : Fact (MeasurableSet U)] [hb : Fact (Bornology.IsBounded U)]
  [hψ : Fact (ContinuousOn ψ (closure U))]

omit hU_meas in
private theorem exists_exp_neg_bounds :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x ∈ U, c₁ ≤ Real.exp (-ψ x) ∧ Real.exp (-ψ x) ≤ c₂ := by
  have hK : IsCompact (closure U) :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hb.out
  obtain ⟨m, M, hmM⟩ :=
    Catlin.Standard.Calculus.CompactBounded.exists_bounds_real_of_continuousOn hK hψ.out
  refine ⟨Real.exp (-max m M), Real.exp (-min m M), Real.exp_pos _, ?_, ?_⟩
  · exact Real.exp_le_exp.mpr (neg_le_neg min_le_max)
  · intro x hx
    have hx' := hmM x (subset_closure hx)
    exact ⟨Real.exp_le_exp.mpr (neg_le_neg (hx'.2.trans (le_max_right m M))),
      Real.exp_le_exp.mpr (neg_le_neg ((min_le_left m M).trans hx'.1))⟩

private theorem weightedL2_integrable (u v : CConvexGromov.L2Form n r) :
    IntegrableOn (fun x => (∑ I : MultiIdx n r,
      star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
        ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) * (Real.exp (-ψ x) : ℂ)) U volume := by
  obtain ⟨_, c₂, _, _, hbd⟩ := exists_exp_neg_bounds U ψ
  have hsum_int : Integrable (fun x => ∑ I : MultiIdx n r,
      star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
        ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) (volume.restrict U) := by
    refine integrable_finsetSum Finset.univ fun I _ => ?_
    have hi : Integrable (fun x =>
        ⟪((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x,
          ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x⟫_ℂ) volume :=
      MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (u.ofLp I) (v.ofLp I)
    have hi' : Integrable (fun x =>
        star (((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((v.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) volume := by
      refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only [RCLike.inner_apply, starRingEnd_apply, mul_comm]
    exact hi'.integrableOn
  have hw_cont : ContinuousOn (fun x => (Real.exp (-ψ x) : ℂ)) U :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).comp_continuousOn
      (hψ.out.mono subset_closure)
  have hw_meas : AEStronglyMeasurable (fun x => (Real.exp (-ψ x) : ℂ)) (volume.restrict U) :=
    hw_cont.aestronglyMeasurable hU_meas.out
  refine (hsum_int.norm.const_mul c₂).mono' (hsum_int.aestronglyMeasurable.mul hw_meas) ?_
  filter_upwards [ae_restrict_mem hU_meas.out] with x hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm c₂]
  exact mul_le_mul_of_nonneg_left (hbd x hx).2 (norm_nonneg _)

private theorem weightedL2_norm_sq_eq (u : WeightedL2 U ψ r) :
    (WeightedMkh.weightedL2Inner U ψ u.val u.val).re =
      ∫ x in U, (∑ I : MultiIdx n r,
        ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x) := by
  unfold WeightedMkh.weightedL2Inner
  have hint := weightedL2_integrable U ψ r u.val u.val
  have hre : (∫ x in U, (∑ I : MultiIdx n r,
      star (((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
        ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) * (Real.exp (-ψ x) : ℂ)).re =
      ∫ x in U, ((∑ I : MultiIdx n r,
        star (((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) * (Real.exp (-ψ x) : ℂ)).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hsum : (∑ I : MultiIdx n r,
      star (((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
        ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) =
      ((∑ I : MultiIdx n r,
        ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
  rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]

omit hb hψ in
private theorem val_norm_sq_eq_setIntegral (u : WeightedL2 U ψ r) :
    ‖u.val‖ ^ 2 = ∫ x in U, ∑ I : MultiIdx n r,
      ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hterm : ∀ I : MultiIdx n r,
      ‖u.val.ofLp I‖ ^ 2 =
        ∫ x in U, ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
    intro I
    have hi : Integrable (fun x =>
        ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u.val.ofLp I))).mp
        (Lp.memLp (u.val.ofLp I))
    have hsplit : (∫ x in U, ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
        (∫ x in Uᶜ, ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) =
        ∫ x, ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
      integral_add_compl hU_meas.out hi
    have hcompl : (∫ x in Uᶜ, ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [u.supported I] with x hx
      rw [hx]
      simp
    have hfull : (∫ x, ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) =
        ‖u.val.ofLp I‖ ^ 2 := by
      have h1 : (‖u.val.ofLp I‖ ^ 2 : ℝ) = (⟪u.val.ofLp I, u.val.ofLp I⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        norm_cast
      rw [h1, MeasureTheory.L2.inner_def]
      have hii := MeasureTheory.L2.integrable_inner (𝕜 := ℂ) (u.val.ofLp I) (u.val.ofLp I)
      have hre : (∫ a : Cn n, ⟪((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) a,
          ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) a⟫_ℂ).re =
          ∫ a : Cn n, (⟪((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) a,
            ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) a⟫_ℂ).re :=
        (Complex.reCLM.integral_comp_comm hii).symm
      rw [hre]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      change _ = RCLike.re (⟪((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x,
        ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x⟫_ℂ)
      rw [inner_self_eq_norm_sq_to_K]
      norm_cast
    linarith
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ fun I _ => ?_]
  exact ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u.val.ofLp I))).mp
    (Lp.memLp (u.val.ofLp I))).integrableOn

private theorem weightedL2_norm_equiv :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧ ∀ u : WeightedL2 U ψ r,
      c₁ * ‖u.val‖ ^ 2 ≤ (WeightedMkh.weightedL2Inner U ψ u.val u.val).re ∧
      (WeightedMkh.weightedL2Inner U ψ u.val u.val).re ≤ c₂ * ‖u.val‖ ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := exists_exp_neg_bounds U ψ
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun u => ?_⟩
  rw [weightedL2_norm_sq_eq U ψ r u, val_norm_sq_eq_setIntegral U ψ r u]
  have hsum_int : IntegrableOn (fun x => ∑ I : MultiIdx n r,
      ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) U volume :=
    integrable_finsetSum Finset.univ fun I _ =>
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (u.val.ofLp I))).mp
        (Lp.memLp (u.val.ofLp I))).integrableOn
  have hw_int : IntegrableOn (fun x => (∑ I : MultiIdx n r,
      ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) U volume := by
    have hre : Integrable (fun x => Complex.reCLM ((∑ I : MultiIdx n r,
        star (((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) * (Real.exp (-ψ x) : ℂ)))
        (volume.restrict U) :=
      Complex.reCLM.integrable_comp (weightedL2_integrable U ψ r u.val u.val)
    refine hre.congr (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    have hsum : (∑ I : MultiIdx n r,
        star (((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) =
        ((∑ I : MultiIdx n r,
          ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [← starRingEnd_apply, Complex.conj_mul']; norm_cast
    change (((∑ I : MultiIdx n r,
        star (((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
          ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) * (Real.exp (-ψ x) : ℂ))).re = _
    rw [hsum, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [← integral_const_mul c₁, ← integral_const_mul c₂]
  constructor
  · refine setIntegral_mono_on (hsum_int.const_mul c₁) hw_int hU_meas.out fun x hx => ?_
    rw [mul_comm c₁]
    exact mul_le_mul_of_nonneg_left (hbd x hx).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · refine setIntegral_mono_on hw_int (hsum_int.const_mul c₂) hU_meas.out fun x hx => ?_
    rw [mul_comm c₂]
    exact mul_le_mul_of_nonneg_left (hbd x hx).2 (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[instance_reducible]
private noncomputable def weightedL2Core :
    InnerProductSpace.Core ℂ (WeightedL2 U ψ r) where
  inner u v := WeightedMkh.weightedL2Inner U ψ u.val v.val
  conj_inner_symm u v := by
    unfold WeightedMkh.weightedL2Inner
    rw [← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [map_mul, map_sum, Complex.conj_ofReal]
    congr 1
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [starRingEnd_apply, star_star, mul_comm]
  re_inner_nonneg u := by
    change 0 ≤ (WeightedMkh.weightedL2Inner U ψ u.val u.val).re
    rw [weightedL2_norm_sq_eq U ψ r u]
    exact setIntegral_nonneg hU_meas.out fun x _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  definite u h := by
    obtain ⟨c₁, _, hc₁, _, hbd⟩ := weightedL2_norm_equiv U ψ r
    have hre : (WeightedMkh.weightedL2Inner U ψ u.val u.val).re = 0 := by rw [h]; rfl
    have hle := (hbd u).1
    rw [hre] at hle
    have hsq0 : ‖u.val‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc₁
    have h0 : ‖u.val‖ = 0 := by nlinarith [norm_nonneg u.val]
    exact WeightedL2.ext (norm_eq_zero.mp h0)
  add_left u v w := by
    unfold WeightedMkh.weightedL2Inner
    rw [← integral_add (weightedL2_integrable U ψ r u.val w.val)
      (weightedL2_integrable U ψ r v.val w.val)]
    have hae : ∀ᵐ x ∂(volume.restrict U), ∀ I : MultiIdx n r,
        (((u + v).val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x =
          ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x +
            ((v.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x := by
      rw [Filter.eventually_all]
      intro I
      exact ae_restrict_of_ae (Lp.coeFn_add (u.val.ofLp I) (v.val.ofLp I))
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hsum : (∑ I : MultiIdx n r,
        star (((u + v).val.ofLp I : CConvexGromov.L2Fn n) x) *
          ((w.val.ofLp I : CConvexGromov.L2Fn n) x)) =
        (∑ I : MultiIdx n r,
          star ((u.val.ofLp I : CConvexGromov.L2Fn n) x) *
            ((w.val.ofLp I : CConvexGromov.L2Fn n) x)) +
        (∑ I : MultiIdx n r,
          star ((v.val.ofLp I : CConvexGromov.L2Fn n) x) *
            ((w.val.ofLp I : CConvexGromov.L2Fn n) x)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hxI := hx I
      simp only [hxI, star_add, add_mul]
    simp only [hsum, add_mul]
  smul_left u v c := by
    unfold WeightedMkh.weightedL2Inner
    rw [← integral_const_mul (starRingEnd ℂ c)]
    have hae : ∀ᵐ x ∂(volume.restrict U), ∀ I : MultiIdx n r,
        (((c • u).val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x =
          c * ((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x := by
      rw [Filter.eventually_all]
      intro I
      exact ae_restrict_of_ae (Lp.coeFn_smul c (u.val.ofLp I))
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    have hsum : (∑ I : MultiIdx n r,
        star (((c • u).val.ofLp I : CConvexGromov.L2Fn n) x) *
          ((v.val.ofLp I : CConvexGromov.L2Fn n) x)) =
        starRingEnd ℂ c * ∑ I : MultiIdx n r,
          star ((u.val.ofLp I : CConvexGromov.L2Fn n) x) *
            ((v.val.ofLp I : CConvexGromov.L2Fn n) x) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      have hxI := hx I
      simp only [hxI, star_mul', starRingEnd_apply]
      ring
    simp only [hsum, mul_assoc]

noncomputable instance instNormedAddCommGroupWeightedL2 :
    NormedAddCommGroup (WeightedL2 U ψ r) :=
  letI : InnerProductSpace.Core ℂ (WeightedL2 U ψ r) := weightedL2Core U ψ r
  letI : Norm (WeightedL2 U ψ r) := InnerProductSpace.Core.toNorm
  NormedAddCommGroup.ofCore (𝕜 := ℂ) (E := WeightedL2 U ψ r)
    (weightedL2Core U ψ r).toNormedSpaceCore

noncomputable instance instInnerProductSpaceWeightedL2 :
    InnerProductSpace ℂ (WeightedL2 U ψ r) :=
  letI : InnerProductSpace.Core ℂ (WeightedL2 U ψ r) := weightedL2Core U ψ r
  letI : Norm (WeightedL2 U ψ r) := InnerProductSpace.Core.toNorm
  let nscore := (weightedL2Core U ψ r).toNormedSpaceCore
  { toModule := inferInstance
    norm_smul_le := fun c u => (nscore.norm_smul c u).le
    inner := (weightedL2Core U ψ r).inner
    norm_sq_eq_re_inner := fun u => by
      change (√(WeightedMkh.weightedL2Inner U ψ u.val u.val).re) ^ 2 =
        (WeightedMkh.weightedL2Inner U ψ u.val u.val).re
      exact Real.sq_sqrt ((weightedL2Core U ψ r).re_inner_nonneg u)
    conj_inner_symm := (weightedL2Core U ψ r).conj_inner_symm
    add_left := (weightedL2Core U ψ r).add_left
    smul_left := (weightedL2Core U ψ r).smul_left }

instance instCompleteSpaceWeightedL2 : CompleteSpace (WeightedL2 U ψ r) := by
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hbd⟩ := weightedL2_norm_equiv U ψ r
  have hnorm_eq : ∀ u : WeightedL2 U ψ r,
      ‖u‖ ^ 2 = (WeightedMkh.weightedL2Inner U ψ u.val u.val).re := fun u => by
    change (√(WeightedMkh.weightedL2Inner U ψ u.val u.val).re) ^ 2 =
      (WeightedMkh.weightedL2Inner U ψ u.val u.val).re
    exact Real.sq_sqrt ((weightedL2Core U ψ r).re_inner_nonneg u)
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  let uSub : ℕ → CConvexGromov.supportedInSubmodule U r := fun k => ⟨(u k).val, (u k).supported⟩
  have huSub_cauchy : CauchySeq uSub := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (Real.sqrt c₁ * ε) (mul_pos (Real.sqrt_pos.mpr hc₁) hε)
    refine ⟨N, fun m hm k hk => ?_⟩
    have hdiff := hN m hm k hk
    rw [dist_eq_norm] at hdiff ⊢
    have hlow : c₁ * ‖uSub m - uSub k‖ ^ 2 ≤ ‖u m - u k‖ ^ 2 := by
      have h1 := (hbd (u m - u k)).1
      rw [← hnorm_eq (u m - u k)] at h1
      exact h1
    have hmul : c₁ * ‖uSub m - uSub k‖ ^ 2 < c₁ * ε ^ 2 := by
      have hsq : ‖u m - u k‖ ^ 2 < (Real.sqrt c₁ * ε) ^ 2 :=
        pow_lt_pow_left₀ hdiff (norm_nonneg _) (by norm_num)
      rw [mul_pow, Real.sq_sqrt hc₁.le] at hsq
      exact hlow.trans_lt hsq
    have hsq_lt : ‖uSub m - uSub k‖ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hmul hc₁.le
    nlinarith [norm_nonneg (uSub m - uSub k)]
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete huSub_cauchy
  refine ⟨⟨w.1, w.2⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hw ⊢
  intro ε hε
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  obtain ⟨N, hN⟩ := hw (ε / Real.sqrt c₂) (div_pos hε (Real.sqrt_pos.mpr hc₂))
  refine ⟨N, fun k hk => ?_⟩
  have hdiff := hN k hk
  rw [dist_eq_norm] at hdiff ⊢
  have hup : ‖u k - ⟨w.1, w.2⟩‖ ^ 2 ≤ c₂ * ‖uSub k - w‖ ^ 2 := by
    have h2 := (hbd (u k - ⟨w.1, w.2⟩)).2
    rw [← hnorm_eq (u k - ⟨w.1, w.2⟩)] at h2
    exact h2
  have hsq : ‖u k - ⟨w.1, w.2⟩‖ ^ 2 < ε ^ 2 := by
    have h1 : ‖uSub k - w‖ ^ 2 < (ε / Real.sqrt c₂) ^ 2 :=
      pow_lt_pow_left₀ hdiff (norm_nonneg _) (by norm_num)
    rw [div_pow, Real.sq_sqrt hc₂.le] at h1
    calc ‖u k - ⟨w.1, w.2⟩‖ ^ 2
        ≤ c₂ * ‖uSub k - w‖ ^ 2 := hup
      _ < c₂ * (ε ^ 2 / c₂) := mul_lt_mul_of_pos_left h1 hc₂
      _ = ε ^ 2 := mul_div_cancel₀ _ hc₂.ne'
  nlinarith [norm_nonneg (u k - ⟨w.1, w.2⟩)]

private noncomputable def toSupportedCLE :
    WeightedL2 U ψ r ≃L[ℂ] CConvexGromov.supportedInSubmodule U r := by
  classical
  let h := Classical.choose_spec (weightedL2_norm_equiv U ψ r)
  let c₁ := Classical.choose (weightedL2_norm_equiv U ψ r)
  let c₂ := Classical.choose h
  have hc₁ : 0 < c₁ := (Classical.choose_spec h).1
  have hc₁₂ : c₁ ≤ c₂ := (Classical.choose_spec h).2.1
  have hbd := (Classical.choose_spec h).2.2
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc₁₂
  have hnorm_eq : ∀ u : WeightedL2 U ψ r,
      ‖u‖ ^ 2 = (WeightedMkh.weightedL2Inner U ψ u.val u.val).re := fun u => by
    change (√(WeightedMkh.weightedL2Inner U ψ u.val u.val).re) ^ 2 =
      (WeightedMkh.weightedL2Inner U ψ u.val u.val).re
    exact Real.sq_sqrt ((weightedL2Core U ψ r).re_inner_nonneg u)
  let e : WeightedL2 U ψ r ≃ₗ[ℂ] CConvexGromov.supportedInSubmodule U r :=
    { toFun := fun u => ⟨u.val, u.supported⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun w => ⟨w.1, w.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hle_fwd : ∀ u : WeightedL2 U ψ r, ‖e u‖ ≤ (Real.sqrt c₁)⁻¹ * ‖u‖ := by
    intro u
    have hsq : (Real.sqrt c₁ * ‖e u‖) ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₁.le]
      have h1 := (hbd u).1
      rwa [← hnorm_eq u] at h1
    have hnn1 : 0 ≤ Real.sqrt c₁ * ‖e u‖ := mul_nonneg (Real.sqrt_nonneg c₁) (norm_nonneg _)
    have hmul : Real.sqrt c₁ * ‖e u‖ ≤ ‖u‖ := by
      nlinarith [norm_nonneg u]
    exact (le_inv_mul_iff₀ (Real.sqrt_pos.mpr hc₁)).mpr hmul
  have hle_bwd : ∀ w : CConvexGromov.supportedInSubmodule U r, ‖e.symm w‖ ≤ Real.sqrt c₂ * ‖w‖ := by
    intro w
    have hsq : ‖e.symm w‖ ^ 2 ≤ (Real.sqrt c₂ * ‖w‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hc₂.le]
      have h2 := (hbd (e.symm w)).2
      rwa [← hnorm_eq (e.symm w)] at h2
    have hnn2 : 0 ≤ Real.sqrt c₂ * ‖w‖ := mul_nonneg (Real.sqrt_nonneg c₂) (norm_nonneg _)
    nlinarith [norm_nonneg (e.symm w)]
  exact
    { e with
      continuous_toFun := (e.toLinearMap.mkContinuous (Real.sqrt c₁)⁻¹ hle_fwd).continuous
      continuous_invFun := (e.symm.toLinearMap.mkContinuous (Real.sqrt c₂) hle_bwd).continuous }

end WeightedL2Space

/-! ### 1. Weighted `∂̄` Hilbert complex & adjoint identification -/

/-- Weighted `∂̄` `HilbertComplex` on `WeightedL2 U ψ` for bounded open `U` and `ψ` continuous on
`closure U`. -/
noncomputable def weightedDbarHilbertComplex {n : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContinuousOn ψ (closure U)) :
    CConvexGromov.HilbertComplex :=
  letI : Fact (MeasurableSet U) := ⟨hU.measurableSet⟩
  letI : Fact (Bornology.IsBounded U) := ⟨hb⟩
  letI : Fact (ContinuousOn ψ (closure U)) := ⟨hψ⟩
  let E := fun r : ℕ => toSupportedCLE U ψ r
  { H := fun r => WeightedL2 U ψ r
    instNormedAddCommGroup := fun _ => inferInstance
    instInnerProductSpace := fun _ => inferInstance
    instCompleteSpace := fun _ => inferInstance
    T := fun q =>
      let P := (E q).toContinuousLinearMap.prodMap (E (q + 1)).toContinuousLinearMap
      { graph := (CConvexGromov.dbarClosedDenseOp U hU q).graph.comap P.toLinearMap
        isClosed_graph :=
          (CConvexGromov.dbarClosedDenseOp U hU q).isClosed_graph.preimage P.continuous
        functional_zero := fun {y} hy => by
          have hy' : (0, E (q + 1) y) ∈ (CConvexGromov.dbarClosedDenseOp U hU q).graph := by
            change (E q 0, E (q + 1) y) ∈ (CConvexGromov.dbarClosedDenseOp U hU q).graph at hy
            rwa [map_zero] at hy
          have hy0 : E (q + 1) y = 0 :=
            (CConvexGromov.dbarClosedDenseOp U hU q).functional_zero hy'
          exact (E (q + 1)).injective (by rw [hy0, map_zero])
        dense_dom := by
          rw [dense_iff_inter_open]
          intro V hV_open ⟨x, hxV⟩
          let V' : Set (CConvexGromov.supportedInSubmodule U q) := (E q).symm ⁻¹' V
          have hV'_open : IsOpen V' := hV_open.preimage (E q).symm.continuous
          have hxV' : E q x ∈ V' := by simpa [V'] using hxV
          obtain ⟨y', hy'_V', y'_out, hy'_graph⟩ :=
            (dense_iff_inter_open.mp (CConvexGromov.dbarClosedDenseOp U hU q).dense_dom)
              V' hV'_open ⟨E q x, hxV'⟩
          refine ⟨(E q).symm y', hy'_V', ⟨(E (q + 1)).symm y'_out, ?_⟩⟩
          change (E q ((E q).symm y'), E (q + 1) ((E (q + 1)).symm y'_out)) ∈
            (CConvexGromov.dbarClosedDenseOp U hU q).graph
          rw [(E q).apply_symm_apply, (E (q + 1)).apply_symm_apply]
          exact hy'_graph }
    comp_zero := fun q {x} {y} hxy => by
      change (E q x, E (q + 1) y) ∈ (CConvexGromov.dbarClosedDenseOp U hU q).graph at hxy
      change (E (q + 1) y, E (q + 1 + 1) 0) ∈
        (CConvexGromov.dbarClosedDenseOp U hU (q + 1)).graph
      rw [map_zero]
      exact (CConvexGromov.dbarHilbertComplex U hU).comp_zero q hxy }

theorem mem_weightedDbar_adjoint_iff {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContinuousOn ψ (closure U))
    {v : WeightedL2 U ψ (q + 1)} {h : WeightedL2 U ψ q} :
    (v, h) ∈ ((weightedDbarHilbertComplex U hU hb hψ).T q).adjoint.graph ↔
      WeightedMkh.IsWeightedDbarStar U ψ v.val h.val := by
  constructor
  · intro hadj
    refine ⟨h.supported, fun w f hw hwf => ?_⟩
    let w' : (weightedDbarHilbertComplex U hU hb hψ).H q := ⟨w, hw⟩
    let f' : (weightedDbarHilbertComplex U hU hb hψ).H (q + 1) := ⟨f, hwf.1⟩
    have hgraph : (w', f') ∈ ((weightedDbarHilbertComplex U hU hb hψ).T q).graph := hwf
    exact hadj w' f' hgraph
  · intro hwt w f hwf
    exact hwt.2 w.val f.val w.supported hwf

/-! ### 2. `(0, q + 1)` smooth bounded Hörmander solver -/

private theorem memLp_indicator_realMul_l2Fn {n : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {a : Cn n → ℝ} (ha : Continuous a)
    (f : CConvexGromov.L2Fn n) :
    MemLp (U.indicator (fun x => (a x : ℂ) * (f : Cn n → ℂ) x)) 2 volume := by
  have hK : IsCompact (closure U) :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hb
  obtain ⟨C, _, hC⟩ :=
    Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK ha
  have hmeas : AEStronglyMeasurable
      (U.indicator (fun x => (a x : ℂ) * (f : Cn n → ℂ) x)) volume :=
    ((Complex.continuous_ofReal.comp ha).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)).indicator hU.measurableSet
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hf_int : Integrable (fun x => ‖(f : Cn n → ℂ) x‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  refine (hf_int.const_mul (C ^ 2)).mono' (hmeas.norm.pow 2) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem hx, norm_mul, mul_pow, Complex.norm_real]
    have hax : ‖a x‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hC x (subset_closure hx)) 2
    exact mul_le_mul_of_nonneg_right hax (sq_nonneg _)
  · rw [Set.indicator_of_notMem hx, norm_zero, sq, mul_zero]
    exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

private noncomputable def scaleRealWeightedL2_val {n r : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {a : Cn n → ℝ} (ha : Continuous a)
    (u : CConvexGromov.L2Form n r) : CConvexGromov.L2Form n r :=
  WithLp.toLp 2 fun I =>
    (memLp_indicator_realMul_l2Fn U hU hb ha (u.ofLp I)).toLp
      (U.indicator (fun x => (a x : ℂ) * ((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x))

private noncomputable def scaleRealWeightedL2 {n r : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (ψ : Cn n → ℝ) {a : Cn n → ℝ} (ha : Continuous a)
    (u : CConvexGromov.L2Form n r) : WeightedL2 U ψ r where
  val := scaleRealWeightedL2_val U hU hb ha u
  supported := by
    intro I
    have hcoe : (((scaleRealWeightedL2_val U hU hb ha u).ofLp I :
        CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
        U.indicator (fun x => (a x : ℂ) * ((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) :=
      MemLp.coeFn_toLp (memLp_indicator_realMul_l2Fn U hU hb ha (u.ofLp I))
    filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_mem hU.measurableSet.compl] with x hx hxC
    change (((scaleRealWeightedL2_val U hU hb ha u).ofLp I :
      CConvexGromov.L2Fn n) : Cn n → ℂ) x = 0
    rw [hx, Set.indicator_of_notMem hxC]

private theorem scaleRealWeightedL2_coeFn {n r : ℕ} (U : Set (Cn n)) (hU : IsOpen U)
    (hb : Bornology.IsBounded U) (ψ : Cn n → ℝ) {a : Cn n → ℝ} (ha : Continuous a)
    (u : CConvexGromov.L2Form n r) (I : MultiIdx n r) :
    (((scaleRealWeightedL2 U hU hb ψ ha u).val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ)
      =ᵐ[volume]
      U.indicator (fun x => (a x : ℂ) * ((u.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x) :=
  MemLp.coeFn_toLp (memLp_indicator_realMul_l2Fn U hU hb ha (u.ofLp I))

private theorem mem_weightedDbar_graph_iff {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContinuousOn ψ (closure U))
    {u : (weightedDbarHilbertComplex U hU hb hψ).H q}
    {f : (weightedDbarHilbertComplex U hU hb hψ).H (q + 1)} :
    (u, f) ∈ ((weightedDbarHilbertComplex U hU hb hψ).T q).graph ↔
      CConvexGromov.IsDbar U u.val f.val :=
  Iff.rfl

private theorem weightedDbar_norm_sq_eq {n r : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    (hb : Bornology.IsBounded U) {ψ : Cn n → ℝ} (hψ : ContinuousOn ψ (closure U))
    (u : (weightedDbarHilbertComplex U hU hb hψ).H r) :
    ‖u‖ ^ 2 = ∫ x in U, (∑ I : MultiIdx n r,
      ‖((u.val.ofLp I : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x) := by
  let C := weightedDbarHilbertComplex U hU hb hψ
  have hre : ‖u‖ ^ 2 = (WeightedMkh.weightedL2Inner U ψ u.val u.val).re :=
    (C.instInnerProductSpace r).norm_sq_eq_re_inner u
  rw [hre]
  exact @weightedL2_norm_sq_eq n U ψ r ⟨hU.measurableSet⟩ ⟨hb⟩ ⟨hψ⟩ u

private theorem hilbert_complex_preimage_of_ker_est (C : CConvexGromov.HilbertComplex) (q : ℕ)
    {B : ℝ} (hB : 0 ≤ B) {w : C.H (q + 1)}
    (key_est : ∀ (b : C.H (q + 1)) (h : C.H q), (b, h) ∈ (C.T q).adjoint.graph →
      ‖⟪w, b⟫_ℂ‖ ≤ B * ‖h‖) :
    ∃ a : C.H q, (a, w) ∈ (C.T q).graph ∧ ‖a‖ ≤ B := by
  classical
  have well_def : ∀ (b₁ b₂ : C.H (q + 1)) (h : C.H q),
      (b₁, h) ∈ (C.T q).adjoint.graph → (b₂, h) ∈ (C.T q).adjoint.graph →
      ⟪w, b₁⟫_ℂ = ⟪w, b₂⟫_ℂ := by
    intro b₁ b₂ h hb₁ hb₂
    have hsub : (b₁ - b₂, (0 : C.H q)) ∈ (C.T q).adjoint.graph := by
      simpa using (C.T q).adjoint.graph.sub_mem hb₁ hb₂
    have h0 := key_est (b₁ - b₂) 0 hsub
    simp only [norm_zero, mul_zero, norm_le_zero_iff, inner_sub_right] at h0
    exact sub_eq_zero.mp h0
  let R : Submodule ℂ (C.H q) := (C.T q).adjoint.ran
  let ℓ_lin : R →ₗ[ℂ] ℂ :=
    { toFun := fun x => ⟪w, Classical.choose x.2⟫_ℂ
      map_add' := fun x y => by
        have hx := Classical.choose_spec x.2
        have hy := Classical.choose_spec y.2
        have hxy := Classical.choose_spec (x + y).2
        have hsum : (Classical.choose x.2 + Classical.choose y.2, (x + y).1) ∈
            (C.T q).adjoint.graph := (C.T q).adjoint.graph.add_mem hx hy
        rw [well_def _ _ (x + y).1 hxy hsum, inner_add_right]
      map_smul' := fun c x => by
        have hx := Classical.choose_spec x.2
        have hcx := Classical.choose_spec (c • x).2
        have hsm : (c • Classical.choose x.2, (c • x).1) ∈ (C.T q).adjoint.graph :=
          (C.T q).adjoint.graph.smul_mem c hx
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [well_def _ _ (c • x).1 hcx hsm, inner_smul_right] }
  have hℓ_bound : ∀ x : R, ‖ℓ_lin x‖ ≤ B * ‖x‖ :=
    fun x => key_est (Classical.choose x.2) x.1 (Classical.choose_spec x.2)
  let ℓ₀ : StrongDual ℂ R := ℓ_lin.mkContinuous B hℓ_bound
  have hℓ₀_norm : ‖ℓ₀‖ ≤ B := ℓ₀.opNorm_le_bound hB hℓ_bound
  obtain ⟨ℓ, hℓ_ext, hℓ_norm⟩ := exists_extension_norm_eq R ℓ₀
  let a : C.H q := (InnerProductSpace.toDual ℂ (C.H q)).symm ℓ
  have ha_graph : (a, w) ∈ (C.T q).graph := by
    rw [← (C.T q).adjoint_adjoint]
    intro b h hbh
    let x : R := ⟨h, ⟨b, hbh⟩⟩
    have hah : ⟪a, h⟫_ℂ = ⟪w, b⟫_ℂ := by
      calc ⟪a, h⟫_ℂ
          = ℓ h := InnerProductSpace.toDual_symm_apply
        _ = ℓ x := rfl
        _ = ℓ₀ x := hℓ_ext x
        _ = ⟪w, Classical.choose x.2⟫_ℂ := rfl
        _ = ⟪w, b⟫_ℂ := well_def _ b h (Classical.choose_spec x.2) hbh
    calc ⟪h, a⟫_ℂ
        = starRingEnd ℂ ⟪a, h⟫_ℂ := (inner_conj_symm h a).symm
      _ = starRingEnd ℂ ⟪w, b⟫_ℂ := by rw [hah]
      _ = ⟪b, w⟫_ℂ := inner_conj_symm b w
  have ha_norm : ‖a‖ ≤ B := by
    calc ‖a‖
        = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ ℓ
      _ = ‖ℓ₀‖ := hℓ_norm
      _ ≤ B := hℓ₀_norm
  exact ⟨a, ha_graph, ha_norm⟩

theorem hormander_smooth_bounded_zero_p {n q : ℕ} {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hpc : CConvexGromov.IsPseudoconvex U)
    (hs : CConvexGromov.HasSmoothBoundary U)
    {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_psh : CConvexGromov.IsContinuousPSH U φ)
    {g : CConvexGromov.L2Form n (q + 1)} (hg_supp : CConvexGromov.SupportedIn U g)
    (hg_dbar : CConvexGromov.IsDbar U g 0) :
    ∃ a : CConvexGromov.L2Form n q,
      CConvexGromov.SupportedIn U a ∧
      CConvexGromov.IsDbar U a g ∧
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((a.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x)) ≤
        ∫ x in U, (∑ J : MultiIdx n (q + 1),
          ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x) := by
  classical
  have hU : IsOpen U := hpc.1
  have hφ_psh_vec : ∀ x ∈ U, ∀ ξ : Cn n, 0 ≤ CConvexGromov.leviFormVec φ x ξ := by
    intro x hx ξ
    rw [← leviAt_cplx_re_eq_leviFormVec]
    exact (Catlin.Standard.Psh.isContinuousPSH_iff_hessian_sum_nonneg hU hφ.contDiffOn).mp
      hφ_psh x hx ξ
  let ψ : Cn n → ℝ := fun z => φ z + 2 * Real.log (1 + ‖z‖ ^ 2)
  have hψ_cd : ContDiff ℝ 2 ψ := by
    refine hφ.add (contDiff_const.mul ?_)
    refine (contDiff_const.add (contDiff_norm_sq ℝ (n := 2))).log fun z => ?_
    positivity
  have hψ_cont : ContinuousOn ψ (closure U) := hψ_cd.continuous.continuousOn
  have hexp_ψ : ∀ x : Cn n, Real.exp (-ψ x) = (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x) := by
    intro x
    have h1x : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hrpow : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) = Real.exp (-(2 * Real.log (1 + ‖x‖ ^ 2))) := by
      rw [Real.rpow_def_of_pos h1x]
      ring_nf
    rw [hrpow, ← Real.exp_add]
    dsimp only [ψ]
    ring_nf
  set C := weightedDbarHilbertComplex U hU hb hψ_cont
  let w : C.H (q + 1) := ⟨g, hg_supp⟩
  have hw_ker : w ∈ (C.T (q + 1)).ker := (mem_weightedDbar_graph_iff hU hb hψ_cont).mpr hg_dbar
  let M_g : ℝ := ∫ x in U, (∑ J : MultiIdx n (q + 1),
    ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)
  have hM_g_nn : 0 ≤ M_g :=
    setIntegral_nonneg hU.measurableSet fun x _ =>
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Real.exp_pos _).le
  let wPos : Cn n → ℝ := fun z => 1 + ‖z‖ ^ 2
  let wNeg : Cn n → ℝ := fun z => (1 + ‖z‖ ^ 2)⁻¹
  have hwPos_cont : Continuous wPos := continuous_const.add (continuous_norm.pow 2)
  have hwNeg_cont : Continuous wNeg :=
    hwPos_cont.inv₀ fun z => (by positivity : 0 < 1 + ‖z‖ ^ 2).ne'
  let u₁ : C.H (q + 1) := scaleRealWeightedL2 U hU hb ψ hwPos_cont g
  have hu1_sq : ‖u₁‖ ^ 2 = M_g := by
    rw [weightedDbar_norm_sq_eq hU hb hψ_cont u₁]
    refine setIntegral_congr_ae hU.measurableSet ?_
    filter_upwards
      [ae_all_iff.mpr fun J => scaleRealWeightedL2_coeFn U hU hb ψ hwPos_cont g J]
      with x hx hxU
    rw [hexp_ψ x]
    have h1x_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hsq : (1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_add h1x_pos]
      norm_num
    have hsum : (∑ J : MultiIdx n (q + 1),
        ‖((u₁.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) =
        (1 + ‖x‖ ^ 2) ^ 2 * ∑ J : MultiIdx n (q + 1),
          ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hx J, Set.indicator_of_mem hxU, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg h1x_pos.le]
    rw [hsum]
    calc ((1 + ‖x‖ ^ 2) ^ 2 * ∑ J : MultiIdx n (q + 1),
            ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
            ((1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x))
        = ((1 + ‖x‖ ^ 2) ^ 2 * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)) *
            ((∑ J : MultiIdx n (q + 1),
              ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)) := by
            ring
      _ = (∑ J : MultiIdx n (q + 1),
            ‖((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x) := by
            rw [hsq, one_mul]
  have hu1_norm : ‖u₁‖ = Real.sqrt M_g := by
    rw [← Real.sqrt_sq (norm_nonneg u₁), hu1_sq]
  have key_est : ∀ (b : C.H (q + 1)) (h : C.H q), (b, h) ∈ (C.T q).adjoint.graph →
      ‖⟪w, b⟫_ℂ‖ ≤ Real.sqrt M_g * ‖h‖ := by
    intro b h hbh
    let K := (C.T (q + 1)).ker
    let Pb := K.starProjection b
    obtain ⟨hPb_ker, hPb_adj, _, _⟩ := C.proj_ker_mem_adjoint q hbh
    have horth : ⟪w, b - Pb⟫_ℂ = 0 :=
      (K.mem_orthogonal (b - Pb)).mp (K.sub_starProjection_mem_orthogonal b) w hw_ker
    have hw_eq : ⟪w, b⟫_ℂ = ⟪w, Pb⟫_ℂ := sub_eq_zero.mp (by rwa [← inner_sub_right])
    let u₂ : C.H (q + 1) := scaleRealWeightedL2 U hU hb ψ hwNeg_cont Pb.val
    have hinner_eq : ⟪u₁, u₂⟫_ℂ = ⟪w, Pb⟫_ℂ := by
      change WeightedMkh.weightedL2Inner U ψ u₁.val u₂.val =
        WeightedMkh.weightedL2Inner U ψ w.val Pb.val
      unfold WeightedMkh.weightedL2Inner
      refine setIntegral_congr_ae hU.measurableSet ?_
      filter_upwards
        [ae_all_iff.mpr fun J => scaleRealWeightedL2_coeFn U hU hb ψ hwPos_cont g J,
         ae_all_iff.mpr fun J => scaleRealWeightedL2_coeFn U hU hb ψ hwNeg_cont Pb.val J]
        with x hx1 hx2 hxU
      have hwPos_mul : (wPos x : ℂ) * (wNeg x : ℂ) = 1 := by
        norm_cast
        exact mul_inv_cancel₀ (by positivity : 0 < 1 + ‖x‖ ^ 2).ne'
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [hx1 J, hx2 J, Set.indicator_of_mem hxU, Set.indicator_of_mem hxU]
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      calc ((wPos x : ℂ) * (starRingEnd ℂ) (((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x)) *
            ((wNeg x : ℂ) * ((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x)
          = ((wPos x : ℂ) * (wNeg x : ℂ)) *
              ((starRingEnd ℂ) (((g.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
                ((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) := by ring
        _ = (starRingEnd ℂ) (((w.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x) *
              ((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x := by
            rw [hwPos_mul, one_mul]
    have hu2_sq : ‖u₂‖ ^ 2 =
        ∫ x in U, (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) *
          (∑ J : MultiIdx n (q + 1),
            ‖((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-ψ x) := by
      rw [weightedDbar_norm_sq_eq hU hb hψ_cont u₂]
      refine setIntegral_congr_ae hU.measurableSet ?_
      filter_upwards
        [ae_all_iff.mpr fun J => scaleRealWeightedL2_coeFn U hU hb ψ hwNeg_cont Pb.val J]
        with x hx hxU
      have h1x_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
      have hrpow : ((1 + ‖x‖ ^ 2)⁻¹) ^ 2 = (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) := by
        rw [Real.rpow_neg h1x_pos.le, Real.rpow_two, inv_pow]
      have hsum : (∑ J : MultiIdx n (q + 1),
          ‖((u₂.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) =
          (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * ∑ J : MultiIdx n (q + 1),
            ‖((Pb.val.ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [hx J, Set.indicator_of_mem hxU, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr h1x_pos.le), hrpow]
      rw [hsum]
    have hPb_dbar0 : CConvexGromov.IsDbar U Pb.val 0 :=
      (mem_weightedDbar_graph_iff hU hb hψ_cont).mp hPb_ker
    have hPb_wstar : WeightedMkh.IsWeightedDbarStar U ψ Pb.val h.val :=
      (mem_weightedDbar_adjoint_iff hU hb hψ_cont).mp hPb_adj
    have hmkh := WeightedMkh.weighted_mkh_ineq hb hpc hs hφ hφ_psh_vec
      Pb.supported hPb_dbar0 hPb_wstar
    have hdv_zero :
        (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
          ‖(((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) = 0 := by
      have hae : ∀ J : MultiIdx n (q + 1 + 1),
          (((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ)
            =ᵐ[volume] 0 := fun _ => by
        simpa using Lp.coeFn_zero (α := Cn n) ℂ 2 volume
      have hzero : (fun x => (∑ J : MultiIdx n (q + 1 + 1),
          ‖(((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J :
            CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x))
          =ᵐ[volume.restrict U] 0 := by
        filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hae)] with x hx
        simp only [Pi.zero_apply]
        have hsum0 : (∑ J : MultiIdx n (q + 1 + 1),
            ‖(((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J :
              CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) = 0 := by
          refine Finset.sum_eq_zero fun J _ => ?_
          rw [hx J, Pi.zero_apply, norm_zero, sq, mul_zero]
        rw [hsum0, zero_mul]
      rw [integral_congr_ae hzero]
      simp
    have hh_sq :
        (∫ x in U, (∑ K : MultiIdx n q,
          ‖((h.val.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) =
          ‖h‖ ^ 2 :=
      (weightedDbar_norm_sq_eq hU hb hψ_cont h).symm
    have hmkh' :
        2 * ((q : ℝ) + 1) * ‖u₂‖ ^ 2 ≤
          (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
            ‖(((0 : CConvexGromov.L2Form n (q + 1 + 1)).ofLp J :
              CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x)) +
          ∫ x in U, (∑ K : MultiIdx n q,
            ‖((h.val.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-ψ x) := by
      change _ ≤ _ at hmkh
      rwa [hu2_sq]
    rw [hdv_zero, hh_sq, zero_add] at hmkh'
    have hq_ge : (1 : ℝ) ≤ 2 * ((q : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) q]
    have hu2_le_mul : ‖u₂‖ ^ 2 ≤ 2 * ((q : ℝ) + 1) * ‖u₂‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hq_ge
    have hu2_sq_le : ‖u₂‖ ^ 2 ≤ ‖h‖ ^ 2 := hu2_le_mul.trans hmkh'
    have hu2_le : ‖u₂‖ ≤ ‖h‖ := by nlinarith [norm_nonneg u₂, norm_nonneg h]
    calc ‖⟪w, b⟫_ℂ‖
        = ‖⟪w, Pb⟫_ℂ‖ := by rw [hw_eq]
      _ = ‖⟪u₁, u₂⟫_ℂ‖ := by rw [hinner_eq]
      _ ≤ ‖u₁‖ * ‖u₂‖ := norm_inner_le_norm u₁ u₂
      _ ≤ Real.sqrt M_g * ‖h‖ := by
          rw [hu1_norm]
          exact mul_le_mul_of_nonneg_left hu2_le (Real.sqrt_nonneg _)
  obtain ⟨a, ha_graph, ha_norm⟩ :=
    hilbert_complex_preimage_of_ker_est C q (Real.sqrt_nonneg M_g) key_est
  have ha_sq : ‖a‖ ^ 2 ≤ M_g := by
    calc ‖a‖ ^ 2
        ≤ (Real.sqrt M_g) ^ 2 := by gcongr
      _ = M_g := Real.sq_sqrt hM_g_nn
  have ha_int_eq :
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((a.val.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x)) = ‖a‖ ^ 2 := by
    rw [weightedDbar_norm_sq_eq hU hb hψ_cont a]
    refine setIntegral_congr_ae hU.measurableSet (Filter.Eventually.of_forall fun x _ => ?_)
    rw [hexp_ψ x, mul_assoc]
  have ha_dbar : CConvexGromov.IsDbar U a.val g :=
    (mem_weightedDbar_graph_iff hU hb hψ_cont).mp ha_graph
  refine ⟨a.val, a.supported, ha_dbar, ?_⟩
  rw [ha_int_eq]
  exact ha_sq

/-! ### 3. Full `(p, q + 1)` smooth bounded solver (`pf-p10-hormander-smoothSolve`) -/

/-- Hörmander weighted `L²` existence on a bounded smooth pseudoconvex domain `U ⊆ ℂⁿ` for a
global `C²` plurisubharmonic weight `φ` and arbitrary `(p, q + 1)`-form `f`. -/
theorem hormander_smooth_bounded {n p q : ℕ} {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hpc : CConvexGromov.IsPseudoconvex U)
    (hs : CConvexGromov.HasSmoothBoundary U)
    {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ_psh : CConvexGromov.IsContinuousPSH U φ)
    {f : PQForm n p (q + 1)}
    (hf_l2 : MemWeightedL2Form U (fun z => (φ z : EReal)) f)
    (hf_dbar : IsDistributionalDbar U f 0) :
    ∃ u : PQForm n p q,
      MemEuclidL2LocForm U u ∧
      IntegrableOn (fun z => ‖u z‖ ^ 2) U volume ∧
      IsDistributionalDbar U u f ∧
      (∫⁻ z in U, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
          EReal.exp (-(φ z : EReal))) ≤
        ∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(φ z : EReal)) := by
  classical
  have hU : IsOpen U := hpc.1
  have hK : IsCompact (closure U) :=
    Catlin.Standard.Calculus.CompactBounded.isCompact_closure_of_isBounded hb
  have hExp_cont : Continuous (fun z : Cn n => Real.exp (-φ z)) :=
    Real.continuous_exp.comp hφ.continuous.neg
  obtain ⟨c₁, hc₁_pos, hc₁⟩ :=
    Catlin.Standard.Calculus.CompactBounded.exists_pos_lower_bound_of_continuousOn hK
      hExp_cont.continuousOn (fun _ _ => Real.exp_pos _)
  obtain ⟨c₂, hc₂_pos, hc₂⟩ :=
    Catlin.Standard.Calculus.CompactBounded.exists_pos_bound_of_continuous hK hExp_cont
  have hexp_eq : ∀ z : Cn n, EReal.exp (-(φ z : EReal)) = ENNReal.ofReal (Real.exp (-φ z)) := by
    intro z
    rw [← EReal.coe_neg, EReal.exp_coe]
  have hf_int : IntegrableOn (fun z => ‖f z‖ ^ 2) U volume := by
    have hle_lint : ENNReal.ofReal c₁ * (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2)) ≤
        ∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(φ z : EReal)) := by
      rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine MeasureTheory.lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      rw [hexp_eq z, mul_comm (ENNReal.ofReal c₁)]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (hc₁ z (subset_closure hz)))
        zero_le
    have hlt_mul : ENNReal.ofReal c₁ * (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2)) < ⊤ :=
      lt_of_le_of_lt hle_lint hf_l2.2
    have hlt : (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2)) < ⊤ := by
      by_contra hnot
      have htop : (∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2)) = ⊤ := top_le_iff.mp (not_lt.mp hnot)
      have hc1_ne : ENNReal.ofReal c₁ ≠ 0 := (ENNReal.ofReal_pos.mpr hc₁_pos).ne'
      rw [htop, ENNReal.mul_top hc1_ne] at hlt_mul
      exact (lt_irrefl (⊤ : ℝ≥0∞)) hlt_mul
    refine ⟨hf_l2.1.norm.pow 2, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm_eq : (fun z => ‖‖f z‖ ^ 2‖ₑ) = fun z => ENNReal.ofReal (‖f z‖ ^ 2) := by
      ext z
      rw [Real.enorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [hnorm_eq]
    exact hlt
  have hf_euclid : PQSlice.MemEuclidL2Form U f := ⟨hf_l2.1, hf_int⟩
  let fSlices := PQSlice.pqToL2Slices U hU.measurableSet hf_euclid
  have h0_euclid : PQSlice.MemEuclidL2Form U (0 : PQForm n p (q + 1 + 1)) := by
    refine ⟨aestronglyMeasurable_zero, ?_⟩
    simp
  have hf_slice_dbar : ∀ I : MultiIdx n p,
      CConvexGromov.IsDbar U (koszulSign p • fSlices I) 0 := by
    intro I
    have hs0 := (PQSlice.distributionalDbar_pq_iff_slices hU hf_euclid h0_euclid).mp hf_dbar I
    have hsum0 : (∑ I' : MultiIdx n p,
        ‖PQSlice.pqToL2Slices U hU.measurableSet h0_euclid I'‖ ^ 2) = 0 := by
      rw [PQSlice.sum_norm_sq_pqToL2Slices U hU.measurableSet h0_euclid]
      simp
    have h0_slice : PQSlice.pqToL2Slices U hU.measurableSet h0_euclid I = 0 := by
      have hsq0 : ‖PQSlice.pqToL2Slices U hU.measurableSet h0_euclid I‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hsum0 I (Finset.mem_univ I)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    rw [h0_slice, smul_zero] at hs0
    simpa using hs0.smul (koszulSign p)
  have hsolve : ∀ I : MultiIdx n p, ∃ a : CConvexGromov.L2Form n q,
      CConvexGromov.SupportedIn U a ∧
      CConvexGromov.IsDbar U a (koszulSign p • fSlices I) ∧
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((a.ofLp K : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ x)) ≤
        ∫ x in U, (∑ J : MultiIdx n (q + 1),
          ‖(((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-φ x) := fun I =>
    hormander_smooth_bounded_zero_p hb hpc hs hφ hφ_psh
      ((PQSlice.pqToL2Slices_supportedIn U hU.measurableSet hf_euclid I).smul (koszulSign p))
      (hf_slice_dbar I)
  choose uSlices huSlices_supp huSlices_dbar huSlices_bd using hsolve
  let u : PQForm n p q := PQSlice.l2SlicesToPQ uSlices
  have hu_euclid : PQSlice.MemEuclidL2Form U u :=
    PQSlice.l2SlicesToPQ_memEuclidL2Form U uSlices
  refine ⟨u, memEuclidL2LocForm_of_integrableOn hu_euclid.1 hu_euclid.2, hu_euclid.2, ?_, ?_⟩
  · have hdbar_slices : IsDistributionalDbar U u (PQSlice.l2SlicesToPQ fSlices) :=
      PQSlice.distributionalDbar_l2SlicesToPQ hU huSlices_dbar
    have hae_f := PQSlice.l2SlicesToPQ_pqToL2Slices_ae U hU.measurableSet hf_euclid
    intro I J ψ hψ
    have hLHS : (∫ z in U, PQForm.coeff f I J z * ψ z) =
        ∫ z in U, PQForm.coeff (PQSlice.l2SlicesToPQ fSlices) I J z * ψ z := by
      refine integral_congr_ae ?_
      filter_upwards [hae_f] with z hz
      have hcoeff : PQForm.coeff f I J z = PQForm.coeff (PQSlice.l2SlicesToPQ fSlices) I J z :=
        (congrArg (fun v => FormFiber.coeff v I J) hz).symm
      rw [hcoeff]
    rw [hLHS]
    exact hdbar_slices I J ψ hψ
  · let w : Cn n → ℝ≥0∞ := fun z =>
      ENNReal.ofReal ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z))
    have hLHS_rew :
        (∫⁻ z in U, ENNReal.ofReal (‖u z‖ ^ 2 * (1 + ‖z‖ ^ 2) ^ (-2 : ℝ)) *
            EReal.exp (-(φ z : EReal))) =
          ∫⁻ z in U, ENNReal.ofReal (‖u z‖ ^ 2) * w z := by
      refine lintegral_congr fun z => ?_
      rw [hexp_eq z, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
    rw [hLHS_rew, PQSlice.lintegral_mul_norm_sq_l2SlicesToPQ U w uSlices]
    have hwt_bd : ∀ z ∈ U, (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z) ≤ c₂ := by
      intro z hz
      have h1z : (1 : ℝ) ≤ 1 + ‖z‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hrpow_le : (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) ≤ 1 := by
        rw [Real.rpow_neg (by positivity), Real.rpow_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ h1z)
      have hexp_le : Real.exp (-φ z) ≤ c₂ := by
        have h1 := hc₂ z (subset_closure hz)
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      calc (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)
          ≤ 1 * Real.exp (-φ z) := mul_le_mul_of_nonneg_right hrpow_le (Real.exp_pos _).le
        _ = Real.exp (-φ z) := one_mul _
        _ ≤ c₂ := hexp_le
    have hu_slice_int : ∀ I : MultiIdx n p, IntegrableOn (fun z =>
        (∑ K : MultiIdx n q,
          ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
          (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) U volume := by
      intro I
      have hsum_int : Integrable (fun z => ∑ K : MultiIdx n q,
          ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) (volume.restrict U) := by
        refine integrable_finsetSum Finset.univ fun K _ => ?_
        exact ((memLp_two_iff_integrable_sq_norm
          (Lp.aestronglyMeasurable ((uSlices I).ofLp K))).mp
          (Lp.memLp ((uSlices I).ofLp K))).integrableOn
      have hwt_meas : AEStronglyMeasurable
          (fun z => (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) (volume.restrict U) :=
        (((continuous_const.add (continuous_norm.pow 2)).rpow_const fun z =>
          Or.inl (by positivity : 0 < 1 + ‖z‖ ^ 2).ne').mul hExp_cont).aestronglyMeasurable
      have hmeas : AEStronglyMeasurable (fun z =>
          (∑ K : MultiIdx n q,
            ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
            (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) (volume.restrict U) :=
        (hsum_int.aestronglyMeasurable.mul hwt_meas).congr
          (Filter.Eventually.of_forall fun z => by simp only [Pi.mul_apply]; ring)
      refine (hsum_int.const_mul c₂).mono' hmeas ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
      have hsum_nn : 0 ≤ ∑ K : MultiIdx n q,
          ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hrew : (∑ K : MultiIdx n q,
          ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
          (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z) =
          ((1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) *
            ∑ K : MultiIdx n q, ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2 := by ring
      rw [hrew, Real.norm_of_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le) hsum_nn)]
      exact mul_le_mul_of_nonneg_right (hwt_bd z hz) hsum_nn
    have hLHS_ofReal :
        (∑ I : MultiIdx n p, ∫⁻ z in U,
          ENNReal.ofReal (∑ K : MultiIdx n q,
            ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) * w z) =
          ENNReal.ofReal (∑ I : MultiIdx n p, ∫ z in U,
            (∑ K : MultiIdx n q,
              ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) := by
      have hterm : ∀ I : MultiIdx n p,
          (∫⁻ z in U, ENNReal.ofReal (∑ K : MultiIdx n q,
            ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) * w z) =
            ENNReal.ofReal (∫ z in U, (∑ K : MultiIdx n q,
              ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) := by
        intro I
        have hcongr : (fun z => ENNReal.ofReal (∑ K : MultiIdx n q,
            ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) * w z) =
            fun z => ENNReal.ofReal ((∑ K : MultiIdx n q,
              ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z)) := by
          ext z
          rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_assoc]
        rw [hcongr]
        exact (MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hu_slice_int I)
          (Filter.Eventually.of_forall fun z => mul_nonneg (mul_nonneg
            (Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le)).symm
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg]
      intro I _
      exact setIntegral_nonneg hU.measurableSet fun z _ => mul_nonneg (mul_nonneg
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (Real.rpow_nonneg (by positivity) _)) (Real.exp_pos _).le
    have hrhs_slice_eq : ∀ I : MultiIdx n p,
        (∫ x in U, (∑ J : MultiIdx n (q + 1),
          ‖(((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
          Real.exp (-φ x)) =
          ∫ x in U, (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x) := by
      intro I
      refine integral_congr_ae ?_
      have hae_smul : ∀ J : MultiIdx n (q + 1),
          (((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) =ᵐ[volume]
            fun x => koszulSign p * ((fSlices I).ofLp J : CConvexGromov.L2Fn n) x := by
        intro J
        filter_upwards [Lp.coeFn_smul (koszulSign p) ((fSlices I).ofLp J)] with x hx
        exact hx
      have hae_J : ∀ J : MultiIdx n (q + 1),
          (((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ)
            =ᵐ[volume.restrict U] fun x => koszulSign p * PQForm.coeff f I J x := by
        intro J
        filter_upwards [ae_restrict_of_ae (hae_smul J),
          PQSlice.pqToL2Slices_coeFn_ae U hU.measurableSet hf_euclid I J] with x hx1 hx2
        rw [hx1, hx2]
      filter_upwards [ae_all_iff.mpr hae_J] with x hx
      congr 1
      refine Finset.sum_congr rfl fun J _ => ?_
      have hks_norm : ‖koszulSign p‖ = 1 := by simp [koszulSign]
      rw [hx J, norm_mul, hks_norm, one_mul]
    have hf_slice_int : ∀ I : MultiIdx n p, IntegrableOn (fun x =>
        (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x)) U volume := by
      intro I
      have hsum_meas : AEStronglyMeasurable
          (fun x => ∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2)
          (volume.restrict U) := by
        have hterm : ∀ J : MultiIdx n (q + 1), AEStronglyMeasurable
            (fun x => ‖PQForm.coeff f I J x‖ ^ 2) (volume.restrict U) := fun J =>
          ((PiLp.continuous_apply 2 (fun _ => ℂ) (I, J)).comp_aestronglyMeasurable
            hf_l2.1).norm.pow 2
        exact (Finset.aestronglyMeasurable_sum Finset.univ fun J _ => hterm J).congr
          (Filter.Eventually.of_forall fun x => by simp)
      have hmeas_sum : AEStronglyMeasurable (fun x =>
          (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x))
          (volume.restrict U) :=
        hsum_meas.mul hExp_cont.aestronglyMeasurable
      refine (hf_int.const_mul c₂).mono' hmeas_sum ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      have hsum_nn : 0 ≤ ∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp_le : Real.exp (-φ x) ≤ c₂ := by
        have h1 := hc₂ x (subset_closure hx)
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      rw [Real.norm_of_nonneg (mul_nonneg hsum_nn (Real.exp_pos _).le), mul_comm c₂]
      refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (sq_nonneg _)
      rw [FormFiber.norm_sq_eq (f x)]
      exact Finset.single_le_sum
        (f := fun I' : MultiIdx n p => ∑ J : MultiIdx n (q + 1), ‖FormFiber.coeff (f x) I' J‖ ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ I)
    have hf_real_int : IntegrableOn (fun z => ‖f z‖ ^ 2 * Real.exp (-φ z)) U volume := by
      refine (hf_int.const_mul c₂).mono'
        ((hf_l2.1.norm.pow 2).mul hExp_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      have hexp_le : Real.exp (-φ x) ≤ c₂ := by
        have h1 := hc₂ x (subset_closure hx)
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at h1
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le), mul_comm c₂]
      exact mul_le_mul_of_nonneg_left hexp_le (sq_nonneg _)
    have hsum_rhs :
        (∑ I : MultiIdx n p, ∫ x in U,
          (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x)) =
          ∫ z in U, ‖f z‖ ^ 2 * Real.exp (-φ z) := by
      rw [← integral_finsetSum Finset.univ fun I _ => hf_slice_int I]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [← Finset.sum_mul]
      congr 1
      exact (FormFiber.norm_sq_eq (f z)).symm
    have hRHS_ofReal :
        ENNReal.ofReal (∫ z in U, ‖f z‖ ^ 2 * Real.exp (-φ z)) =
          ∫⁻ z in U, ENNReal.ofReal (‖f z‖ ^ 2) * EReal.exp (-(φ z : EReal)) := by
      rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal hf_real_int
        (Filter.Eventually.of_forall fun z => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      refine lintegral_congr fun z => ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _), hexp_eq z]
    rw [hLHS_ofReal, ← hRHS_ofReal]
    refine ENNReal.ofReal_le_ofReal ?_
    calc (∑ I : MultiIdx n p, ∫ z in U,
            (∑ K : MultiIdx n q,
              ‖((uSlices I).ofLp K : CConvexGromov.L2Fn n) z‖ ^ 2) *
              (1 + ‖z‖ ^ 2) ^ (-2 : ℝ) * Real.exp (-φ z))
        ≤ ∑ I : MultiIdx n p, ∫ x in U,
            (∑ J : MultiIdx n (q + 1),
              ‖(((koszulSign p • fSlices I).ofLp J : CConvexGromov.L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
              Real.exp (-φ x) :=
          Finset.sum_le_sum fun I _ => huSlices_bd I
      _ = ∑ I : MultiIdx n p, ∫ x in U,
            (∑ J : MultiIdx n (q + 1), ‖PQForm.coeff f I J x‖ ^ 2) * Real.exp (-φ x) :=
          Finset.sum_congr rfl fun I _ => hrhs_slice_eq I
      _ = ∫ z in U, ‖f z‖ ^ 2 * Real.exp (-φ z) := hsum_rhs

end Catlin.Standard.DbarTheory.Hormander.SmoothPshSolve

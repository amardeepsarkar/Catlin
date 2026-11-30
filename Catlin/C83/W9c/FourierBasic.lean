import Catlin.C83.W9c.AmpObjects
import Catlin.Standard.FourierSobolev.W9FourierBasicShift
import Catlin.Standard.FourierSobolev.W9FourierBasicDeriv
import Catlin.Standard.FourierSobolev.W9FourierBasicDuality
import Catlin.Standard.FourierSobolev.W9FourierBasicFinite
import Catlin.Standard.FourierSobolev.W9FourierBasicSmooth
import Catlin.Standard.FourierSobolev.W9FourierBasicTrace

set_option autoImplicit false

open Catlin
open scoped ContDiff ENNReal

namespace Catlin.C83.W9

/-- `Λ^s` of the zero slice is zero (pointwise inverse-Fourier branch of `sliceBessel`). -/
private theorem sliceBessel_zero_fn {d : ℕ} (s : ℝ) :
    sliceBessel s (fun _ : C87.TangentialSpace d => (0 : ℂ)) = fun _ => 0 := by
  have hF : C87.fourierIntegralRd (fun _ : C87.TangentialSpace d => (0 : ℂ)) = fun _ => 0 := by
    funext ξ
    simp [C87.fourierIntegralRd]
  have hmem : MeasureTheory.MemLp (fun _ : C87.TangentialSpace d => (0 : ℂ)) 2
      MeasureTheory.volume := MeasureTheory.MemLp.zero'
  unfold sliceBessel
  rw [dif_pos hmem, if_pos ⟨MeasureTheory.integrable_zero _ _ _, by simp [hF]⟩]
  funext x
  simp [hF, C87.fourierInvIntegralRd]

/-- `∫⁻ |g|² = ‖g‖_{L²}²` in `ENNReal` form. -/
private theorem lintegral_ofReal_norm_sq_eq {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {g : α → ℂ} (hg : MeasureTheory.AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = MeasureTheory.eLpNorm g 2 μ ^ 2 := by
  have h1 : (fun x => ENNReal.ofReal (‖g x‖ ^ 2)) = fun x => ‖g x‖ₑ ^ (2 : ℝ) := by
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm_eq_enorm, ← ENNReal.rpow_natCast]
    norm_num
  rw [h1, MeasureTheory.lintegral_rpow_enorm_eq_rpow_eLpNorm' (by norm_num : (0 : ℝ) < 2),
    MeasureTheory.eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top hg,
    ← ENNReal.rpow_natCast]
  norm_num

/-- Slicewise Plancherel: `|||g|||_0² = ‖g‖_{L²(ℝ^d)}²` for `g ∈ L²(ℝ^d)`. -/
private theorem sliceTangentialNormSq_zero_eq {d : ℕ} {g : C87.TangentialSpace d → ℂ}
    (hg : MeasureTheory.MemLp g 2 MeasureTheory.volume) :
    sliceTangentialNormSq 0 g = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
  rw [sliceTangentialNormSq_eq_sobolevNormSqFn]
  unfold C87.sobolevNormSqFn C87.sobolevNormSqL2
  rw [dif_pos hg]
  simp only [mul_zero, Real.rpow_zero, one_mul]
  rw [lintegral_ofReal_norm_sq_eq (MeasureTheory.Lp.aestronglyMeasurable _),
    lintegral_ofReal_norm_sq_eq hg.aestronglyMeasurable]
  have h1 : MeasureTheory.eLpNorm (⇑(C87.fourier d (hg.toLp g))) 2 MeasureTheory.volume =
      MeasureTheory.eLpNorm (⇑(hg.toLp g)) 2 MeasureTheory.volume := by
    rw [← MeasureTheory.Lp.enorm_def, ← MeasureTheory.Lp.enorm_def, enorm_eq_nnnorm,
      enorm_eq_nnnorm, LinearIsometryEquiv.nnnorm_map]
  rw [h1, MeasureTheory.eLpNorm_congr_ae hg.coeFn_toLp]

/-- `‖f‖_{L²(ℍ)}² = |||f|||_0²` for `f ∈ L²(ℍ)` (Tonelli and slicewise Plancherel). -/
private theorem flatNormSqENN_eq_scalarTangentialNormSq_zero {n : ℕ} {f : C87.ChartSpace n → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n))) :
    C87.flatNormSqENN f = scalarTangentialNormSq 0 f := by
  have hset : HalfSpace n = (Set.univ : Set (C87.TangentialSpace (2 * n - 1))) ×ˢ Set.Iic 0 := by
    ext y
    simp [C87.halfSpaceClosed]
  have hμ : MeasureTheory.volume.restrict (HalfSpace n) =
      (MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
        (MeasureTheory.volume.restrict (Set.Iic (0 : ℝ))) := by
    rw [hset, MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
      MeasureTheory.Measure.restrict_univ]
  rw [hμ] at hf
  have hF : AEMeasurable (fun y : C87.ChartSpace n => ENNReal.ofReal (‖f y‖ ^ 2))
      ((MeasureTheory.volume : MeasureTheory.Measure (C87.TangentialSpace (2 * n - 1))).prod
        (MeasureTheory.volume.restrict (Set.Iic (0 : ℝ)))) :=
    (hf.aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hflat : C87.flatNormSqENN f = ∫⁻ t in Set.Iic (0 : ℝ),
      ∫⁻ x : C87.TangentialSpace (2 * n - 1), ENNReal.ofReal (‖f (x, t)‖ ^ 2) := by
    unfold C87.flatNormSqENN
    change ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(MeasureTheory.volume.restrict (HalfSpace n)) = _
    rw [hμ, MeasureTheory.lintegral_prod_symm _ hF]
  have hfin : ∫⁻ t in Set.Iic (0 : ℝ),
      ∫⁻ x : C87.TangentialSpace (2 * n - 1), ENNReal.ofReal (‖f (x, t)‖ ^ 2) ≠ ⊤ := by
    rw [← hflat]
    unfold C87.flatNormSqENN
    change ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂(MeasureTheory.volume.restrict (HalfSpace n)) ≠ ⊤
    rw [hμ, lintegral_ofReal_norm_sq_eq hf.aestronglyMeasurable]
    exact ENNReal.pow_ne_top (MeasureTheory.memLp_iff.mp hf).ne
  have hae_fin := MeasureTheory.ae_lt_top' hF.lintegral_prod_left' hfin
  have hae_meas := hf.aestronglyMeasurable.prodMk_right
  rw [hflat]
  unfold scalarTangentialNormSq
  refine MeasureTheory.lintegral_congr_ae ?_
  filter_upwards [hae_fin, hae_meas] with t ht hmeas
  have hmem : MeasureTheory.MemLp (fun x' => f (x', t)) 2 MeasureTheory.volume := by
    refine MeasureTheory.memLp_iff.mpr ?_
    have h2 := lintegral_ofReal_norm_sq_eq hmeas
    rw [h2] at ht
    by_contra hcon
    rw [not_lt, top_le_iff] at hcon
    rw [hcon] at ht
    simp at ht
  rw [sliceTangentialNormSq_zero_eq hmem]

/-- [c83:aux:W9-fourier-basic] Elementary properties of the tangential Sobolev norm `|||·|||_s` and tangential Bessel potential `Λ^s` on the closed lower half-space `ℍ`: (1) Bessel potential shift under `|||f|||_{σ₁} < ⊤`, monotonicity in the Sobolev index, `‖f‖_{L²(ℍ)} = |||f|||_0` on `L²(ℍ)`, and tangential derivative bounds on `C_c^∞(ℍ)`; (2) `L²(ℍ)` duality pairing bound in `H^a × H^{-a}` and `Λ^s` symmetry under `|||f|||_s < ⊤` and `|||g|||_s < ⊤`; (3) smooth bounded half-space action, half-space derivative commutation, finite tangential norms, boundary Fourier multiplier formula, and boundary trace vanishing preservation for `Λ^s` on `C_c^∞(ℍ)`. -/
theorem fourierBasic {n : ℕ} (s m σ₁ : ℝ) :
    (∀ f : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
      (scalarTangentialNorm σ₁ f < ⊤ →
        scalarTangentialNorm m (tangentialBessel σ₁ f) =
          scalarTangentialNorm (m + σ₁) f) ∧
      (∀ {m' : ℝ}, m ≤ m' → scalarTangentialNorm m f ≤ scalarTangentialNorm m' f) ∧
      (C87.flatNormSqENN f) ^ (1 / 2 : ℝ) = scalarTangentialNorm 0 f ∧
      C87.flatNormSqENN f = scalarTangentialNormSq 0 f) ∧
    (∀ f : C87.ChartSpace n → ℂ,
      SmoothOnHalfSpaceW9 Set.univ f →
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
      (∀ i : Fin (2 * n - 1),
        scalarTangentialNorm (m - 1) (partialTangentialH i f) ≤ scalarTangentialNorm m f ∧
        scalarTangentialNorm (m - 1) (C87.partialTangential i f) ≤ scalarTangentialNorm m f) ∧
      (∀ γ : Fin (2 * n - 1) → ℕ,
        (C87.flatNormSqENN
            ((List.finRange (2 * n - 1)).foldr
              (fun i h => (partialTangentialH i)^[γ i] h) f)) ^ (1 / 2 : ℝ) ≤
          scalarTangentialNorm (tanMultiOrder γ : ℝ) f ∧
        (C87.flatNormSqENN (partialTangentialMidx γ f)) ^ (1 / 2 : ℝ) ≤
          scalarTangentialNorm (tanMultiOrder γ : ℝ) f)) ∧
    (∀ f g : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
      MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
      (∀ a : ℝ,
        ENNReal.ofReal ‖∫ y in HalfSpace n, f y * starRingEnd ℂ (g y)‖ ≤
          scalarTangentialNorm a f * scalarTangentialNorm (-a) g ∧
        ENNReal.ofReal
            ‖∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
              f (x', t) * starRingEnd ℂ (g (x', t))‖ ≤
          scalarTangentialNorm a f * scalarTangentialNorm (-a) g) ∧
      (scalarTangentialNorm s f < ⊤ →
        scalarTangentialNorm s g < ⊤ →
        ((∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
            tangentialBessel s f (x', t) * starRingEnd ℂ (g (x', t))) =
          (∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
            f (x', t) * starRingEnd ℂ (tangentialBessel s g (x', t)))) ∧
        (MeasureTheory.AEStronglyMeasurable (tangentialBessel s f)
            (MeasureTheory.volume.restrict (HalfSpace n)) →
          MeasureTheory.AEStronglyMeasurable (tangentialBessel s g)
            (MeasureTheory.volume.restrict (HalfSpace n)) →
          (∫ y in HalfSpace n, tangentialBessel s f y * starRingEnd ℂ (g y)) =
            (∫ y in HalfSpace n, f y * starRingEnd ℂ (tangentialBessel s g y))))) ∧
    (∀ f : C87.ChartSpace n → ℂ,
      SmoothOnHalfSpaceW9 Set.univ f →
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
      SmoothOnHalfSpaceW9 Set.univ (tangentialBessel s f) ∧
      (∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ y ∈ HalfSpaceOpen n, ‖iteratedFDeriv ℝ k (tangentialBessel s f) y‖ ≤ B) ∧
      (∀ (a : ℕ) (β : Fin (2 * n - 1) → ℕ), ∃ B : ℝ, 0 ≤ B ∧
        ∀ y ∈ HalfSpace n,
          ‖(partialNormalH)^[a]
              ((List.finRange (2 * n - 1)).foldr
                (fun i h => (partialTangentialH i)^[β i] h) (tangentialBessel s f)) y‖ ≤ B) ∧
      (∀ (a : ℕ) (β : Fin (2 * n - 1) → ℕ),
        Set.EqOn
          ((partialNormalH)^[a]
            ((List.finRange (2 * n - 1)).foldr
              (fun i h => (partialTangentialH i)^[β i] h) (tangentialBessel s f)))
          (tangentialBessel s
            ((partialNormalH)^[a]
              ((List.finRange (2 * n - 1)).foldr
                (fun i h => (partialTangentialH i)^[β i] h) f)))
          (HalfSpace n)) ∧
      (∀ m' : ℝ, scalarTangentialNorm m' f < ⊤) ∧
      (∀ ξ' : C87.TangentialSpace (2 * n - 1),
        fourierHatIntegral (fun x' => tangentialBessel s f (x', 0)) ξ' =
          besselSymbol s ξ' * fourierHatIntegral (fun x' => f (x', 0)) ξ') ∧
      ((fun ξ' : C87.TangentialSpace (2 * n - 1) =>
          partialFourier (tangentialBessel s f) (ξ', 0)) =ᶠ[MeasureTheory.ae MeasureTheory.volume]
        fun ξ' => besselSymbol s ξ' * partialFourier f (ξ', 0)) ∧
      ((∀ x' : C87.TangentialSpace (2 * n - 1), f (x', 0) = 0) →
        ∀ x' : C87.TangentialSpace (2 * n - 1), tangentialBessel s f (x', 0) = 0)) := by
  -- Blueprint Step (1): slicewise Plancherel and pointwise symbol inequalities, integrated in `t`.
  have step1_shift : ∀ f : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
      scalarTangentialNorm σ₁ f < ⊤ →
        scalarTangentialNorm m (tangentialBessel σ₁ f) = scalarTangentialNorm (m + σ₁) f :=
    Catlin.Standard.FourierSobolev.W9FourierBasicShift.tangentialBessel_norm_shift m σ₁
  have step1_flat : ∀ f : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
      C87.flatNormSqENN f = scalarTangentialNormSq 0 f :=
    fun f hf => flatNormSqENN_eq_scalarTangentialNormSq_zero hf
  have step1_deriv : ∀ f : C87.ChartSpace n → ℂ,
      SmoothOnHalfSpaceW9 Set.univ f →
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
      (∀ i : Fin (2 * n - 1),
        scalarTangentialNorm (m - 1) (partialTangentialH i f) ≤ scalarTangentialNorm m f ∧
        scalarTangentialNorm (m - 1) (C87.partialTangential i f) ≤ scalarTangentialNorm m f) ∧
      (∀ γ : Fin (2 * n - 1) → ℕ,
        (C87.flatNormSqENN
            ((List.finRange (2 * n - 1)).foldr
              (fun i h => (partialTangentialH i)^[γ i] h) f)) ^ (1 / 2 : ℝ) ≤
          scalarTangentialNorm (tanMultiOrder γ : ℝ) f ∧
        (C87.flatNormSqENN (partialTangentialMidx γ f)) ^ (1 / 2 : ℝ) ≤
          scalarTangentialNorm (tanMultiOrder γ : ℝ) f) :=
    Catlin.Standard.FourierSobolev.W9FourierBasicDeriv.tangentialDeriv_bounds m
  -- Blueprint Step (2): Plancherel per slice and Cauchy--Schwarz in `(ξ', t)`; real multiplier.
  have step2 : ∀ f g : C87.ChartSpace n → ℂ,
      MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
      MeasureTheory.MemLp g 2 (MeasureTheory.volume.restrict (HalfSpace n)) →
      (∀ a : ℝ,
        ENNReal.ofReal ‖∫ y in HalfSpace n, f y * starRingEnd ℂ (g y)‖ ≤
          scalarTangentialNorm a f * scalarTangentialNorm (-a) g ∧
        ENNReal.ofReal
            ‖∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
              f (x', t) * starRingEnd ℂ (g (x', t))‖ ≤
          scalarTangentialNorm a f * scalarTangentialNorm (-a) g) ∧
      (scalarTangentialNorm s f < ⊤ →
        scalarTangentialNorm s g < ⊤ →
        ((∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
            tangentialBessel s f (x', t) * starRingEnd ℂ (g (x', t))) =
          (∫ t in Set.Iic (0 : ℝ), ∫ x' : C87.TangentialSpace (2 * n - 1),
            f (x', t) * starRingEnd ℂ (tangentialBessel s g (x', t)))) ∧
        (MeasureTheory.AEStronglyMeasurable (tangentialBessel s f)
            (MeasureTheory.volume.restrict (HalfSpace n)) →
          MeasureTheory.AEStronglyMeasurable (tangentialBessel s g)
            (MeasureTheory.volume.restrict (HalfSpace n)) →
          (∫ y in HalfSpace n, tangentialBessel s f y * starRingEnd ℂ (g y)) =
            (∫ y in HalfSpace n, f y * starRingEnd ℂ (tangentialBessel s g y)))) :=
    Catlin.Standard.FourierSobolev.W9FourierBasicDuality.duality_and_symmetry s
  -- Blueprint Step (3): `(1 + |ξ'|²)^N f̂` bounded uniformly in `t`; all tangential norms finite.
  have step3 : ∀ f : C87.ChartSpace n → ℂ,
      SmoothOnHalfSpaceW9 Set.univ f →
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
      ∀ m' : ℝ, scalarTangentialNorm m' f < ⊤ :=
    Catlin.Standard.FourierSobolev.W9FourierBasicFinite.tangentialNorm_finite_of_smooth
  -- Blueprint Step 4: Fourier inversion and differentiation under the integral sign.
  have step4a : ∀ f : C87.ChartSpace n → ℂ,
      SmoothOnHalfSpaceW9 Set.univ f →
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
      SmoothOnHalfSpaceW9 Set.univ (tangentialBessel s f) ∧
      (∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧
        ∀ y ∈ HalfSpaceOpen n, ‖iteratedFDeriv ℝ k (tangentialBessel s f) y‖ ≤ B) ∧
      (∀ (a : ℕ) (β : Fin (2 * n - 1) → ℕ), ∃ B : ℝ, 0 ≤ B ∧
        ∀ y ∈ HalfSpace n,
          ‖(partialNormalH)^[a]
              ((List.finRange (2 * n - 1)).foldr
                (fun i h => (partialTangentialH i)^[β i] h) (tangentialBessel s f)) y‖ ≤ B) ∧
      (∀ (a : ℕ) (β : Fin (2 * n - 1) → ℕ),
        Set.EqOn
          ((partialNormalH)^[a]
            ((List.finRange (2 * n - 1)).foldr
              (fun i h => (partialTangentialH i)^[β i] h) (tangentialBessel s f)))
          (tangentialBessel s
            ((partialNormalH)^[a]
              ((List.finRange (2 * n - 1)).foldr
                (fun i h => (partialTangentialH i)^[β i] h) f)))
          (HalfSpace n)) :=
    Catlin.Standard.FourierSobolev.W9FourierBasicSmooth.tangentialBessel_smooth s
  -- Blueprint Step 4 (setting `t = 0`): boundary Fourier multiplier formula.
  have step4b : ∀ f : C87.ChartSpace n → ℂ,
      SmoothOnHalfSpaceW9 Set.univ f →
      (∃ K : Set (C87.ChartSpace n), IsCompact K ∧ ∀ y ∈ HalfSpace n, y ∉ K → f y = 0) →
      (∀ ξ' : C87.TangentialSpace (2 * n - 1),
        fourierHatIntegral (fun x' => tangentialBessel s f (x', 0)) ξ' =
          besselSymbol s ξ' * fourierHatIntegral (fun x' => f (x', 0)) ξ') ∧
      ((fun ξ' : C87.TangentialSpace (2 * n - 1) =>
          partialFourier (tangentialBessel s f) (ξ', 0)) =ᶠ[MeasureTheory.ae MeasureTheory.volume]
        fun ξ' => besselSymbol s ξ' * partialFourier f (ξ', 0)) :=
    Catlin.Standard.FourierSobolev.W9FourierBasicTrace.tangentialBessel_boundary_fourier s
  -- Step 4, last claim: a vanishing boundary slice has vanishing `Λ^s` boundary slice.
  have step4_zero : ∀ f : C87.ChartSpace n → ℂ,
      (∀ x' : C87.TangentialSpace (2 * n - 1), f (x', 0) = 0) →
        ∀ x' : C87.TangentialSpace (2 * n - 1), tangentialBessel s f (x', 0) = 0 := by
    intro f hzero x'
    show sliceBessel s (fun x'' => f (x'', (0 : ℝ))) x' = 0
    rw [show (fun x'' => f (x'', (0 : ℝ))) = fun _ => (0 : ℂ) from funext hzero,
      sliceBessel_zero_fn]
  refine ⟨fun f hf => ⟨step1_shift f hf, fun hmm' => scalarTangentialNorm_mono hmm' f, ?_,
      step1_flat f hf⟩, step1_deriv, step2, fun f hf hK => ?_⟩
  · rw [step1_flat f hf]
    rfl
  · obtain ⟨h1, h2, h3, h4⟩ := step4a f hf hK
    obtain ⟨h5, h6⟩ := step4b f hf hK
    exact ⟨h1, h2, h3, h4, step3 f hf hK, h5, h6, step4_zero f⟩

end Catlin.C83.W9

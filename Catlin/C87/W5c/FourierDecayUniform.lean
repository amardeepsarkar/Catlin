import Catlin.C87.W5a.Fourier
import Catlin.Cited.FourierL2
import Catlin.Cited.IntegrabilityBracket

set_option autoImplicit false

open scoped ContDiff

namespace Catlin.C87

section FourierDecayUniformHelpers

open MeasureTheory

variable {d : ℕ}

/-- Tangential slice derivative: `∂_v (G(·, r))(x) = DG(x, r)(v, 0)`. -/
private theorem fdu_slice_fderiv_apply {G : TangentialSpace d × ℝ → ℂ}
    (hG : Differentiable ℝ G) (r : ℝ) (x v : TangentialSpace d) :
    fderiv ℝ (fun x' => G (x', r)) x v = fderiv ℝ G (x, r) (v, 0) := by
  have h : HasFDerivAt (fun x' : TangentialSpace d => (x', r))
      ((ContinuousLinearMap.id ℝ (TangentialSpace d)).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const r x)
  have h2 := ((hG (x, r)).hasFDerivAt.comp x h).fderiv
  rw [show (fun x' => G (x', r)) = G ∘ (fun x' : TangentialSpace d => (x', r)) from rfl, h2]
  simp

/-- Tangential directional derivative `(D_v G)(x, r) = DG(x, r)(v, 0)` on `ℝ^d × ℝ`. -/
private noncomputable def fduTanDeriv (v : TangentialSpace d) (G : TangentialSpace d × ℝ → ℂ) :
    TangentialSpace d × ℝ → ℂ :=
  fun y => fderiv ℝ G y (v, 0)

/-- Tangential `1 - Δ_x` on `ℝ^d × ℝ`. -/
private noncomputable def fduOneSubLap (G : TangentialSpace d × ℝ → ℂ) :
    TangentialSpace d × ℝ → ℂ :=
  fun y => G y - ∑ i : Fin d,
    fduTanDeriv (EuclideanSpace.basisFun (Fin d) ℝ i)
      (fduTanDeriv (EuclideanSpace.basisFun (Fin d) ℝ i) G) y

private theorem fdu_contDiff_tanDeriv {G : TangentialSpace d × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (v : TangentialSpace d) : ContDiff ℝ ∞ (fduTanDeriv v G) := by
  unfold fduTanDeriv
  exact (contDiff_infty_iff_fderiv.1 hG).2.clm_apply contDiff_const

private theorem fdu_hasCompactSupport_tanDeriv {G : TangentialSpace d × ℝ → ℂ}
    (hG : HasCompactSupport G) (v : TangentialSpace d) :
    HasCompactSupport (fduTanDeriv v G) := by
  unfold fduTanDeriv
  exact hG.fderiv_apply (𝕜 := ℝ) _

private theorem fdu_hasCompactSupport_sum {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (F : ι → α → ℂ) (hF : ∀ i, HasCompactSupport (F i)) :
    HasCompactSupport (fun y => ∑ i ∈ s, F i y) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp only [Finset.sum_empty]
    exact HasCompactSupport.zero
  · intro a s ha ih
    simp_rw [Finset.sum_insert ha]
    exact (hF a).add ih

private theorem fdu_contDiff_oneSubLap {G : TangentialSpace d × ℝ → ℂ} (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fduOneSubLap G) := by
  unfold fduOneSubLap
  exact hG.sub (ContDiff.sum fun i _ => fdu_contDiff_tanDeriv (fdu_contDiff_tanDeriv hG _) _)

private theorem fdu_hasCompactSupport_oneSubLap {G : TangentialSpace d × ℝ → ℂ}
    (hG : HasCompactSupport G) : HasCompactSupport (fduOneSubLap G) := by
  have hs := fdu_hasCompactSupport_sum Finset.univ _ (fun i : Fin d =>
    fdu_hasCompactSupport_tanDeriv
      (fdu_hasCompactSupport_tanDeriv hG (EuclideanSpace.basisFun (Fin d) ℝ i))
      (EuclideanSpace.basisFun (Fin d) ℝ i))
  have h := hG.add hs.neg
  unfold fduOneSubLap
  convert h using 1

private theorem fdu_hasCompactSupport_iterate {G : TangentialSpace d × ℝ → ℂ}
    (hG : HasCompactSupport G) (k : ℕ) : HasCompactSupport (fduOneSubLap^[k] G) := by
  induction k with
  | zero => exact hG
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact fdu_hasCompactSupport_oneSubLap ih

private theorem fdu_slice_contDiff {G : TangentialSpace d × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (r : ℝ) : ContDiff ℝ ∞ (fun x : TangentialSpace d => G (x, r)) :=
  hG.comp (contDiff_id.prodMk contDiff_const)

private theorem fdu_slice_hasCompactSupport {G : TangentialSpace d × ℝ → ℂ}
    (hG : HasCompactSupport G) (r : ℝ) :
    HasCompactSupport (fun x : TangentialSpace d => G (x, r)) :=
  HasCompactSupport.intro (hG.isCompact.image continuous_fst) fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, r), h, rfl⟩

/-- The slice of the tangential `1 - Δ_x` is `1 - Δ` of the slice. -/
private theorem fdu_slice_oneSubLap {G : TangentialSpace d × ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    (r : ℝ) :
    (fun y => (fun x => G (x, r)) y - Laplacian.laplacian (fun x => G (x, r)) y) =
      fun x => fduOneSubLap G (x, r) := by
  have hGd : Differentiable ℝ G := hG.differentiable (by simp)
  have hDG : ∀ w, Differentiable ℝ (fduTanDeriv w G) := fun w =>
    (fdu_contDiff_tanDeriv hG w).differentiable (by simp)
  have hs := fdu_slice_contDiff hG r
  have hfd : Differentiable ℝ (fderiv ℝ (fun x' : TangentialSpace d => G (x', r))) :=
    (contDiff_infty_iff_fderiv.1 hs).2.differentiable (by simp)
  have h1 : ∀ w, (fun x => fderiv ℝ (fun x' => G (x', r)) x w) =
      fun x => fduTanDeriv w G (x, r) := by
    intro w; funext x; exact fdu_slice_fderiv_apply hGd r x w
  have h2 : ∀ y w, fderiv ℝ (fderiv ℝ (fun x' => G (x', r))) y w w =
      fduTanDeriv w (fduTanDeriv w G) (y, r) := by
    intro y w
    have h3 : fderiv ℝ (fun x => fderiv ℝ (fun x' => G (x', r)) x w) y w =
        fderiv ℝ (fderiv ℝ (fun x' => G (x', r))) y w w := by
      rw [fderiv_clm_apply (hfd y) (differentiableAt_const w)]
      simp
    rw [← h3, h1 w]
    exact fdu_slice_fderiv_apply (hDG w) r y w
  funext y
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (v := EuclideanSpace.basisFun (Fin d) ℝ)]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
  rfl

private theorem fdu_iterate_slice {ψ : TangentialSpace d × ℝ → ℂ} (hψ : ContDiff ℝ ∞ ψ)
    (r : ℝ) (k : ℕ) :
    ContDiff ℝ ∞ (fduOneSubLap^[k] ψ) ∧
    ((fun g : TangentialSpace d → ℂ => fun y => g y - Laplacian.laplacian g y)^[k]
        (fun x => ψ (x, r))) =
      fun x => (fduOneSubLap^[k] ψ) (x, r) := by
  induction k with
  | zero => exact ⟨hψ, rfl⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply']
      exact fdu_contDiff_oneSubLap ih.1
    · rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.2]
      exact fdu_slice_oneSubLap ih.1 r

end FourierDecayUniformHelpers

/-- [pde:lem:W5-fourier-decay] For `ψ ∈ C_c^∞(ℝ^{d+1})` and `M ≥ 0`, each slice `ζ ↦ ⟨ζ⟩^M |ℱ(ψ(·, r))(ζ)|` is integrable on `ℝ^d` and `K̄_M(ψ) := sup_{r ∈ ℝ} K_M(ψ(·, r)) < ∞`. -/
theorem fourierDecayUniform {d : ℕ} {ψ : TangentialSpace d × ℝ → ℂ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_supp : HasCompactSupport ψ)
    {M : ℝ} (hM : 0 ≤ M) :
    (∀ r : ℝ, MeasureTheory.Integrable
      (fun ζ : TangentialSpace d =>
        japaneseBracket ζ ^ M * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖)) ∧
    BddAbove (Set.range fun r : ℝ =>
      ∫ ζ : TangentialSpace d,
        japaneseBracket ζ ^ M * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) := by
  -- Step 1: `N` with `2N > d + M`, and `(1 + |ζ|²)^N ψ̂(·, r) = ℱ((1 - Δ_x)^N ψ(·, r))`.
  set N : ℕ := ⌈((d : ℝ) + M) / 2⌉₊ + 1 with hNdef
  have hN : (d : ℝ) + M < 2 * (N : ℝ) := by
    have := Nat.le_ceil (((d : ℝ) + M) / 2)
    rw [hNdef]; push_cast; linarith
  set H : TangentialSpace d × ℝ → ℂ := fduOneSubLap^[N] ψ with hHdef
  have hH_smooth : ContDiff ℝ ∞ H := (fdu_iterate_slice hψ_smooth 0 N).1
  have hH_supp : HasCompactSupport H := fdu_hasCompactSupport_iterate hψ_supp N
  have step1 : ∀ (r : ℝ) (ζ : TangentialSpace d),
      (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖ =
        ‖fourierIntegralRd (fun x => H (x, r)) ζ‖ := by
    intro r ζ
    have h := Catlin.Cited.fourierL2_one_sub_laplacian_pow_compactSupport
      (fdu_slice_contDiff hψ_smooth r) (fdu_slice_hasCompactSupport hψ_supp r) N ζ
    calc (1 + ‖ζ‖ ^ 2) ^ N * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖
        = ‖(((1 + ‖ζ‖ ^ 2 : ℝ) : ℂ) ^ N) * fourierIntegralRd (fun x => ψ (x, r)) ζ‖ := by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = ‖fourierIntegralRd (fun x => H (x, r)) ζ‖ := by
          rw [h, (fdu_iterate_slice hψ_smooth r N).2]
  -- Step 2: `|ℱh(ζ)| ≤ (2π)^{-d/2} ‖h‖_{L¹}` and a uniform `L¹` bound for the slices of `H`.
  obtain ⟨C, hC⟩ := hH_smooth.continuous.bounded_above_of_compact_support hH_supp
  set K₁ : Set (TangentialSpace d) := Prod.fst '' tsupport H with hK₁def
  have hK₁ : IsCompact K₁ := hH_supp.isCompact.image continuous_fst
  have hzero : ∀ (r : ℝ) (x : TangentialSpace d), x ∉ K₁ → H (x, r) = 0 := fun r x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx ⟨(x, r), h, rfl⟩
  set A : ℝ := fourierScale d * (C * MeasureTheory.volume.real K₁) with hAdef
  have step2 : ∀ (r : ℝ) (ζ : TangentialSpace d),
      ‖fourierIntegralRd (fun x => H (x, r)) ζ‖ ≤ A := by
    intro r ζ
    refine (Catlin.Cited.fourierL2_le_L1_compactSupport (fdu_slice_contDiff hH_smooth r)
      (fdu_slice_hasCompactSupport hH_supp r) ζ).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (fourierScale_pos d).le
    have hint : MeasureTheory.Integrable (K₁.indicator fun _ => C) := by
      rw [MeasureTheory.integrable_indicator_iff hK₁.measurableSet]
      exact continuous_const.continuousOn.integrableOn_compact hK₁
    have hle : ∀ x : TangentialSpace d, ‖H (x, r)‖ ≤ K₁.indicator (fun _ => C) x := by
      intro x
      by_cases hx : x ∈ K₁
      · rw [Set.indicator_of_mem hx]; exact hC _
      · rw [Set.indicator_of_notMem hx, hzero r x hx, norm_zero]
    calc ∫ x : TangentialSpace d, ‖H (x, r)‖
        ≤ ∫ x : TangentialSpace d, K₁.indicator (fun _ => C) x :=
          MeasureTheory.integral_mono_of_nonneg
            (MeasureTheory.ae_of_all _ fun x => norm_nonneg _) hint
            (MeasureTheory.ae_of_all _ hle)
      _ = C * MeasureTheory.volume.real K₁ := by
          rw [MeasureTheory.integral_indicator_const _ hK₁.measurableSet, smul_eq_mul, mul_comm]
  -- Step 3: `⟨ζ⟩^M |ψ̂(·, r)(ζ)| ≤ A ⟨ζ⟩^{M - 2N}`, integrable with an `r`-independent bound.
  have hmeas : ∀ r : ℝ, MeasureTheory.AEStronglyMeasurable
      (fourierIntegralRd (fun x => ψ (x, r))) MeasureTheory.volume := by
    intro r
    set g := (fdu_slice_hasCompactSupport hψ_supp r).toSchwartzMap
      (fdu_slice_contDiff hψ_smooth r)
    have hS := (Catlin.Cited.fourierL2 d).1.1.2 g
    have hfun : fourierIntegralRd (fun x => ψ (x, r)) = ⇑(fourierSchwartz d g) := by
      funext ξ; rw [hS ξ]; rfl
    rw [hfun]
    exact (SchwartzMap.continuous _).aestronglyMeasurable
  have step3 : ∀ r : ℝ,
      MeasureTheory.Integrable (fun ζ : TangentialSpace d =>
        japaneseBracket ζ ^ M * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖) ∧
      ∫ ζ : TangentialSpace d,
          japaneseBracket ζ ^ M * ‖fourierIntegralRd (fun x => ψ (x, r)) ζ‖ ≤
        A * ∫ ζ : TangentialSpace d, japaneseBracket ζ ^ (M - 2 * (N : ℝ)) := fun r =>
    Catlin.Cited.integrabilityBracket_tangential_decay_of_pow_le hN (hmeas r) fun ζ => by
      rw [step1 r ζ]; exact step2 r ζ
  exact ⟨fun r => (step3 r).1,
    ⟨A * ∫ ζ : TangentialSpace d, japaneseBracket ζ ^ (M - 2 * (N : ℝ)), by
      rintro _ ⟨r, rfl⟩; exact (step3 r).2⟩⟩

end Catlin.C87

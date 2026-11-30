import Catlin.C87.W8a.Precursor

set_option autoImplicit false

open Catlin
open scoped ContDiff

namespace Catlin.C87.W8

private lemma dz_dzbar_cutoffPhi_continuous (n : ℕ) (a b : Fin n) :
    Continuous (fun y : Cn n => ‖dz a (dzbar b (cplx (cutoffPhi n))) y‖) := by
  have h1 : ContDiffOn ℝ ∞ (cplx (cutoffPhi n)) Set.univ :=
    (contDiff_cutoffPhi n).contDiffOn.cplx
  have h2 : ContDiffOn ℝ ∞ (dzbar b (cplx (cutoffPhi n))) Set.univ :=
    h1.dzbar isOpen_univ b
  have h3 : ContDiffOn ℝ ∞ (dz a (dzbar b (cplx (cutoffPhi n)))) Set.univ :=
    h2.dz isOpen_univ a
  exact (contDiffOn_univ.mp h3).continuous.norm

private lemma dz_dzbar_cutoffPhi_eq_zero_of_one_lt {n : ℕ} (a b : Fin n) {y : Cn n}
    (hy : 1 < ‖y‖) :
    dz a (dzbar b (cplx (cutoffPhi n))) y = 0 := by
  have hopen : IsOpen {z : Cn n | (1 : ℝ) < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hdzbar_zero : ∀ z : Cn n, (1 : ℝ) < ‖z‖ → dzbar b (cplx (cutoffPhi n)) z = 0 := by
    intro z hz
    have hev : cplx (cutoffPhi n) =ᶠ[nhds z] (0 : Cn n → ℂ) := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      simp [cplx_apply, cutoffPhi_eq_zero_of_one_le n hw.le]
    rw [dzbar_congr_of_eventuallyEq hev b]
    simp [dzbar, dzbarDir]
  have hev_dzbar : dzbar b (cplx (cutoffPhi n)) =ᶠ[nhds y] (0 : Cn n → ℂ) := by
    filter_upwards [hopen.mem_nhds hy] with z hz
    exact hdzbar_zero z hz
  rw [dz_congr_of_eventuallyEq hev_dzbar a]
  simp [dz, dzDir]

private lemma bddAbove_dz_dzbar_cutoffPhi (n : ℕ) :
    BddAbove {r : ℝ | ∃ (y : Cn n) (a b : Fin n),
      r = ‖dz a (dzbar b (cplx (cutoffPhi n))) y‖} := by
  have hpair : ∀ p : Fin n × Fin n, ∃ M : ℝ, 0 ≤ M ∧
      ∀ y : Cn n, ‖dz p.1 (dzbar p.2 (cplx (cutoffPhi n))) y‖ ≤ M := by
    intro p
    let f : Cn n → ℝ := fun y => ‖dz p.1 (dzbar p.2 (cplx (cutoffPhi n))) y‖
    have hcomp : IsCompact (Metric.closedBall (0 : Cn n) 1) := isCompact_closedBall 0 1
    have hbdd : BddAbove (f '' Metric.closedBall (0 : Cn n) 1) :=
      hcomp.bddAbove_image (dz_dzbar_cutoffPhi_continuous n p.1 p.2).continuousOn
    obtain ⟨M₀, hM₀⟩ := hbdd
    refine ⟨max 0 M₀, le_max_left _ _, fun y => ?_⟩
    by_cases hy : y ∈ Metric.closedBall (0 : Cn n) 1
    · exact (hM₀ (Set.mem_image_of_mem f hy)).trans (le_max_right _ _)
    · have hy1 : (1 : ℝ) < ‖y‖ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hy
      rw [dz_dzbar_cutoffPhi_eq_zero_of_one_lt p.1 p.2 hy1, norm_zero]
      exact le_max_left _ _
  choose M hM_nonneg hM_bound using hpair
  refine ⟨∑ p : Fin n × Fin n, M p, ?_⟩
  rintro r ⟨y, a, b, rfl⟩
  exact (hM_bound (a, b) y).trans
    (Finset.single_le_sum (fun p _ => hM_nonneg p) (Finset.mem_univ (a, b)))

private lemma deriv_cutoffChi1_continuous : Continuous (deriv cutoffChi1) :=
  contDiff_cutoffChi1.continuous_deriv (by simp)

private lemma deriv2_cutoffChi1_continuous : Continuous (deriv (deriv cutoffChi1)) := by
  have h : deriv (deriv cutoffChi1) = iteratedDeriv 2 cutoffChi1 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h]
  exact contDiff_cutoffChi1.continuous_iteratedDeriv 2 (by simp)

private lemma deriv_cutoffChi1_eq_zero_of_one_lt {s : ℝ} (hs : 1 < s) :
    deriv cutoffChi1 s = 0 ∧ deriv (deriv cutoffChi1) s = 0 := by
  have hev : cutoffChi1 =ᶠ[nhds s] (0 : ℝ → ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hs] with t ht
    exact cutoffChi1_eq_zero_of_one_le ht.le
  have h1 : deriv cutoffChi1 =ᶠ[nhds s] (0 : ℝ → ℝ) := by
    simpa using hev.deriv
  have h2 : deriv (deriv cutoffChi1) =ᶠ[nhds s] (0 : ℝ → ℝ) := by
    simpa using h1.deriv
  exact ⟨h1.eq_of_nhds, h2.eq_of_nhds⟩

private lemma bddAbove_chi1_derivs :
    BddAbove ((fun s : ℝ => |deriv cutoffChi1 s| + |deriv (deriv cutoffChi1) s|) ''
      Set.Ici (1 / 2 : ℝ)) := by
  let f : ℝ → ℝ := fun s => |deriv cutoffChi1 s| + |deriv (deriv cutoffChi1) s|
  have hf_cont : Continuous f :=
    deriv_cutoffChi1_continuous.abs.add deriv2_cutoffChi1_continuous.abs
  have hbdd : BddAbove (f '' Set.Icc (1 / 2 : ℝ) 2) :=
    isCompact_Icc.bddAbove_image hf_cont.continuousOn
  obtain ⟨M₀, hM₀⟩ := hbdd
  refine ⟨max 0 M₀, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  by_cases hs2 : s ≤ 2
  · exact (hM₀ (Set.mem_image_of_mem f ⟨hs, hs2⟩)).trans (le_max_right _ _)
  · have hs1 : 1 < s := by linarith
    obtain ⟨h1, h2⟩ := deriv_cutoffChi1_eq_zero_of_one_lt hs1
    simp only [h1, h2, abs_zero, add_zero]
    exact le_max_left _ _

private lemma iteratedDeriv_eq_zero_of_le {k : ℕ} {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    {c : ℝ} (hzero : ∀ x ≤ c, F x = 0) {x : ℝ} (hx : x ≤ c) :
    iteratedDeriv k F x = 0 := by
  have hlt : ∀ y < c, iteratedDeriv k F y = 0 := fun y hy => by
    have hev : F =ᶠ[nhds y] (0 : ℝ → ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hy] with t ht
      exact hzero t ht.le
    rw [(hev.iteratedDeriv k).eq_of_nhds, iteratedDeriv_const_zero]
  rcases lt_or_eq_of_le hx with hxy | hxc
  · exact hlt x hxy
  · rw [hxc]
    have hcont : Continuous (iteratedDeriv k F) :=
      hF.continuous_iteratedDeriv k (by simp)
    have htend1 : Filter.Tendsto (iteratedDeriv k F) (nhdsWithin c (Set.Iio c))
        (nhds (iteratedDeriv k F c)) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have htend2 : Filter.Tendsto (iteratedDeriv k F) (nhdsWithin c (Set.Iio c)) (nhds 0) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        exact (hlt y hy).symm)
    exact tendsto_nhds_unique htend1 htend2

/-- [c87:aux:W8-cutoffs] Smoothness, range, support, convexity, derivative-vanishing, and finiteness bounds for the fixed cutoff functions `(φ, χ₁, h, χ₂)`. -/
theorem cutoffs (n : ℕ) :
    let φ : Cn n → ℝ := cutoffPhi n
    let χ₁ : ℝ → ℝ := cutoffChi1
    let h : ℝ → ℝ := cutoffH
    let χ₂ : ℝ → ℝ := cutoffChi2
    (ContDiff ℝ ∞ φ ∧
      (∀ y : Cn n, 0 ≤ φ y ∧ φ y ≤ 1) ∧
      (∀ y ∈ Metric.closedBall (0 : Cn n) (1 / 2), φ y = 1) ∧
      (∀ y : Cn n, y ∉ Metric.ball (0 : Cn n) (1 / Real.sqrt 2) → φ y = 0) ∧
      BddAbove {r : ℝ | ∃ (y : Cn n) (a b : Fin n), r = ‖dz a (dzbar b (cplx φ)) y‖} ∧
      (∀ (y : Cn n) (a b : Fin n), ‖dz a (dzbar b (cplx φ)) y‖ ≤ cutoffCPhi n)) ∧
    (ContDiff ℝ ∞ χ₁ ∧
      (∀ s : ℝ, s ≤ 3 / 4 → χ₁ s = s) ∧
      (∀ s : ℝ, 1 ≤ s → χ₁ s = 0) ∧
      (∀ s : ℝ, 1 / 2 ≤ s → 0 ≤ χ₁ s ∧ χ₁ s ≤ 1) ∧
      BddAbove ((fun s : ℝ => |deriv χ₁ s| + |deriv (deriv χ₁) s|) '' Set.Ici (1 / 2 : ℝ)) ∧
      (∀ s : ℝ, 1 / 2 ≤ s → |deriv χ₁ s| + |deriv (deriv χ₁) s| ≤ cutoffCChi)) ∧
    (ContDiff ℝ ∞ h ∧
      (∀ s : ℝ, 0 ≤ h s) ∧
      (∀ s : ℝ, s ≤ 9 / 4 → h s = 0) ∧
      (∀ s : ℝ, 0 ≤ deriv (deriv h) s) ∧
      (∀ s : ℝ, 9 / 4 < s → 0 < deriv (deriv h) s ∧ 0 < deriv h s) ∧
      (∀ s : ℝ, 0 ≤ deriv h s) ∧
      Monotone (deriv h) ∧
      (∀ (k : ℕ) (s : ℝ), s ≤ 9 / 4 → iteratedDeriv k h s = 0) ∧
      0 < cutoffHStar) ∧
    (ContDiff ℝ ∞ χ₂ ∧
      (∀ t : ℝ, 0 ≤ χ₂ t) ∧
      ConvexOn ℝ Set.univ χ₂ ∧
      Monotone χ₂ ∧
      (∀ t : ℝ, t ≤ -1 → χ₂ t = 0) ∧
      (∀ t : ℝ, 1 / 4 ≤ t → χ₂ t = t / 2)) := by
  dsimp only
  have htup := isCutoffTuple_canonical n
  have hbddPhi := bddAbove_dz_dzbar_cutoffPhi n
  have hbddChi1 := bddAbove_chi1_derivs
  refine ⟨⟨htup.smooth_φ, fun y => ⟨htup.φ_nonneg y, htup.φ_le_one y⟩, ?_, ?_, hbddPhi, ?_⟩,
    ⟨htup.smooth_χ₁, htup.χ₁_eq_self, htup.χ₁_eq_zero, htup.χ₁_bounds, hbddChi1, ?_⟩,
    ⟨htup.smooth_h, htup.h_nonneg, htup.h_eq_zero, htup.h_deriv2_nonneg,
      fun s hs => ⟨htup.h_deriv2_pos s hs, htup.h_deriv_pos s hs⟩, ?_, ?_, ?_, cutoffHStar_pos⟩,
    ⟨htup.smooth_χ₂, htup.χ₂_nonneg, htup.χ₂_convex, htup.χ₂_mono, htup.χ₂_eq_zero,
      htup.χ₂_eq_half⟩⟩
  · intro y hy
    exact htup.φ_eq_one y (by simpa [Metric.mem_closedBall, dist_zero_right] using hy)
  · intro y hy
    exact htup.φ_eq_zero y (by simpa [Metric.mem_ball, dist_zero_right] using hy)
  · intro y a b
    exact le_csSup hbddPhi ⟨y, a, b, rfl⟩
  · intro s hs
    exact le_csSup hbddChi1 (Set.mem_image_of_mem _ hs)
  · intro s
    rw [deriv_cutoffH]
    exact cutoffHDeriv_nonneg s
  · rw [deriv_cutoffH]
    exact cutoffHDeriv_mono
  · intro k s hs
    exact iteratedDeriv_eq_zero_of_le contDiff_cutoffH (fun _ hx => cutoffH_eq_zero_of_le hx) hs

end Catlin.C87.W8

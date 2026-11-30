import Catlin.C87.W5b.FrameOps

set_option autoImplicit false

open Catlin

namespace Catlin.C87

/-- Steps 1–2 of `pde:lem:tangential-vanish` in real form: if `g` is differentiable at a boundary
point `z ∈ W ∩ bΩ` and vanishes on `W ∩ bΩ`, then `Dg(z)v = 0` for every real tangent vector `v`
(`Dr(z)v = 0`). Proved in the chart `Φ`: `g = h ∘ Φ` with `h = g ∘ Φ⁻¹`, the last component of
`DΦ(z)v` is `Dr(z)v = 0`, and `h(·, 0)` vanishes on the open boundary slice. -/
private lemma fderiv_eq_zero_of_tangent {n : ℕ} {S : Setting n} {z₀ : Cn n}
    (chart : BoundaryChart S z₀) {g : Cn n → ℂ} {z : Cn n} (hzW : z ∈ chart.W)
    (hzb : z ∈ frontier S.Ω) (hg : DifferentiableAt ℝ g z)
    (hg0 : ∀ w ∈ chart.W ∩ frontier S.Ω, g w = 0) {v : Cn n}
    (hv : fderiv ℝ S.r z v = 0) : fderiv ℝ g z v = 0 := by
  have hy0 : chart.Φ z ∈ chart.Φ '' chart.W := ⟨z, hzW, rfl⟩
  have hΦ : HasFDerivAt chart.Φ (fderiv ℝ chart.Φ z) z :=
    ((chart.smooth_Φ.differentiableOn (by simp) z hzW).differentiableAt
      (chart.isOpen_W.mem_nhds hzW)).hasFDerivAt
  have hΦinv : HasFDerivAt chart.Φinv (fderiv ℝ chart.Φinv (chart.Φ z)) (chart.Φ z) :=
    ((chart.smooth_Φinv.differentiableOn (by simp) _ hy0).differentiableAt
      (chart.isOpen_image.mem_nhds hy0)).hasFDerivAt
  have hgz : HasFDerivAt g (fderiv ℝ g z) (chart.Φinv (chart.Φ z)) := by
    rw [chart.left_inv z hzW]
    exact hg.hasFDerivAt
  set Dh := (fderiv ℝ g z).comp (fderiv ℝ chart.Φinv (chart.Φ z)) with hDh
  have hh : HasFDerivAt (g ∘ chart.Φinv) Dh (chart.Φ z) := hgz.comp (chart.Φ z) hΦinv
  -- Step 1 (chain rule through the chart): `Dg(z) = Dh(Φ z) ∘ DΦ(z)`.
  have step1 : fderiv ℝ g z = Dh.comp (fderiv ℝ chart.Φ z) := by
    have hcomp : HasFDerivAt ((g ∘ chart.Φinv) ∘ chart.Φ) (Dh.comp (fderiv ℝ chart.Φ z)) z :=
      hh.comp z hΦ
    have heq : g =ᶠ[nhds z] (g ∘ chart.Φinv) ∘ chart.Φ := by
      filter_upwards [chart.isOpen_W.mem_nhds hzW] with w hw
      simp only [Function.comp_apply, chart.left_inv w hw]
    exact (hcomp.congr_of_eventuallyEq heq).fderiv
  -- The normal component of `DΦ(z)v` is `Dr(z)v = 0`.
  have hnormal : (fderiv ℝ chart.Φ z v).2 = 0 := by
    have h2 : HasFDerivAt (fun w => (chart.Φ w).2)
        ((ContinuousLinearMap.snd ℝ _ ℝ).comp (fderiv ℝ chart.Φ z)) z := hΦ.snd
    have heqr : S.r =ᶠ[nhds z] fun w => (chart.Φ w).2 := by
      filter_upwards [chart.isOpen_W.mem_nhds hzW] with w hw
      exact (chart.last_eq_r w hw).symm
    have hr := (h2.congr_of_eventuallyEq heqr).fderiv
    rw [hr] at hv
    simpa using hv
  -- Step 2: `h(·, 0)` vanishes on the open slice, so `Dh(Φ z)` kills `(u, 0)`.
  have hz2 : (chart.Φ z).2 = 0 := by
    rw [chart.last_eq_r z hzW]
    exact (S.isDef.frontier_iff z).mp hzb
  have hpair : ((chart.Φ z).1, (0 : ℝ)) = chart.Φ z := Prod.ext rfl hz2.symm
  have step2 : Dh.comp (ContinuousLinearMap.inl ℝ _ ℝ) = 0 := by
    have hh' : HasFDerivAt (g ∘ chart.Φinv) Dh ((chart.Φ z).1, (0 : ℝ)) := by
      rw [hpair]; exact hh
    have hk : HasFDerivAt
        ((g ∘ chart.Φinv) ∘ fun x : TangentialSpace (2 * n - 1) => (x, (0 : ℝ)))
        (Dh.comp (ContinuousLinearMap.inl ℝ _ ℝ)) (chart.Φ z).1 :=
      hh'.comp (chart.Φ z).1 (hasFDerivAt_prodMk_left (chart.Φ z).1 (0 : ℝ))
    have hmem : (chart.Φ z).1 ∈ chartBoundarySlice chart := by
      change ((chart.Φ z).1, (0 : ℝ)) ∈ chart.Φ '' chart.W
      rw [hpair]; exact hy0
    have hk0 : ((g ∘ chart.Φinv) ∘ fun x : TangentialSpace (2 * n - 1) => (x, (0 : ℝ)))
        =ᶠ[nhds (chart.Φ z).1] fun _ => (0 : ℂ) := by
      filter_upwards [(isOpen_chartBoundarySlice chart).mem_nhds hmem] with x hx
      simp only [Function.comp_apply]
      exact hg0 _ (Φinv_mem_W_inter_frontier_of_mem_slice chart hx)
    exact hk.unique ((hasFDerivAt_const (0 : ℂ) (chart.Φ z).1).congr_of_eventuallyEq hk0)
  -- Step 3: combine.
  have hsplit : fderiv ℝ chart.Φ z v =
      ContinuousLinearMap.inl ℝ (TangentialSpace (2 * n - 1)) ℝ (fderiv ℝ chart.Φ z v).1 :=
    Prod.ext rfl (by simpa using hnormal)
  rw [step1, ContinuousLinearMap.comp_apply, hsplit, ← ContinuousLinearMap.comp_apply, step2,
    zero_apply]

/-- [pde:lem:tangential-vanish] If `f ∈ C^1(W ∩ Ω̄)` vanishes on `W ∩ bΩ`, then `L_j f = L̄_j f = 0` on `W ∩ bΩ` for all `1 ≤ j ≤ n - 1`. -/
theorem tangentialVanish {n : ℕ} (S : Setting n) {z₀ : Cn n} (chart : BoundaryChart S z₀)
    {f : Cn n → ℂ} (hf : CkUpToBoundary 1 S.Ω chart.W f)
    (hvan : ∀ z ∈ chart.W ∩ frontier S.Ω, f z = 0) :
    ∀ j : Fin n, j ≠ S.normalIdx → ∀ z ∈ chart.W ∩ frontier S.Ω,
      vfieldApplyClosure S.Ω (chart.L j) f z = 0 ∧
      vfieldApplyBarClosure S.Ω (chart.L j) f z = 0 := by
  intro j hj z hz
  obtain ⟨U', g, hU', hsub, hg, hgf⟩ := hf
  have hzcl : z ∈ closure S.Ω := frontier_subset_closure hz.2
  have hzU' : z ∈ U' := hsub ⟨hz.1, hzcl⟩
  have hU'' : IsOpen (U' ∩ chart.W) := hU'.inter chart.isOpen_W
  have hg'' : ContDiffOn ℝ 1 g (U' ∩ chart.W) := hg.mono Set.inter_subset_left
  have heq'' : Set.EqOn g f ((U' ∩ chart.W) ∩ closure S.Ω) := fun w hw => hgf ⟨hw.1.2, hw.2⟩
  have hgd : DifferentiableAt ℝ g z :=
    (hg.differentiableOn (by simp) z hzU').differentiableAt (hU'.mem_nhds hzU')
  have hg0 : ∀ w ∈ chart.W ∩ frontier S.Ω, g w = 0 := fun w hw =>
    (hgf ⟨hw.1, frontier_subset_closure hw.2⟩).trans (hvan w hw)
  -- Step 1: `L_j r = 0` gives `Dr(z)(L_j z) = Dr(z)(i L_j z) = 0` (`r` real).
  have hr : DifferentiableAt ℝ S.r z := S.isDef.smooth.differentiable (by simp) z
  have hdr : ∀ v, fderiv ℝ (cplx S.r) z v = ((fderiv ℝ S.r z v : ℝ) : ℂ) := by
    intro v
    have h := (Complex.ofRealCLM.hasFDerivAt.comp z hr.hasFDerivAt).fderiv
    change fderiv ℝ (fun w => ((S.r w : ℝ) : ℂ)) z v = _
    rw [show (fun w => ((S.r w : ℝ) : ℂ)) = Complex.ofRealCLM ∘ S.r from rfl, h]
    rfl
  have htan := chart.adapted.tangential j hj z hz.1
  rw [VField.apply_eq_dzDir, dzDir, hdr, hdr] at htan
  have hre := congrArg Complex.re htan
  have him := congrArg Complex.im htan
  simp at hre him
  have hv1 : fderiv ℝ g z (chart.L j z) = 0 :=
    fderiv_eq_zero_of_tangent chart hz.1 hz.2 hgd hg0 (by linarith)
  have hv2 : fderiv ℝ g z (Complex.I • chart.L j z) = 0 :=
    fderiv_eq_zero_of_tangent chart hz.1 hz.2 hgd hg0 (by linarith)
  constructor
  · rw [vfieldApplyClosure_eq_of_ext S.isOpen_Ω hU'' (chart.L j) hg'' heq'' ⟨hzU', hz.1⟩ hzcl,
      VField.apply_eq_dzDir, dzDir, hv1, hv2]
    simp
  · rw [vfieldApplyBarClosure_eq_of_ext S.isOpen_Ω hU'' (chart.L j) hg'' heq'' ⟨hzU', hz.1⟩ hzcl,
      VField.applyBar_eq_dzbarDir, dzbarDir, hv1, hv2]
    simp

end Catlin.C87

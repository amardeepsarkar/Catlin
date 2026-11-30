import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.K1
import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.K1Adjoint
import Catlin.Standard.FourierSobolev.KN.RegEll.Comm.GradCommutator
import Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaL2
import Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta

/-!
# Catlin.Standard.FourierSobolev.KN.RegEll.Comm.GradClosure

(K6) `grad_tanBessel_commutator_bound_closure`: `‖∇ T u‖² ≤ 2 Re ⟨∇u, ∇ T* T u⟩ + C · lower` on the
smooth-`H¹` closure, uniformly in `δ > 0`. Imports (K1), (K1') and (K4).
-/

set_option autoImplicit false

open Catlin MeasureTheory
open scoped ContDiff ENNReal Topology ComplexConjugate InnerProductSpace

namespace Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

section GradClosureHelpers

open Catlin.Standard.DbarTheory.W9Friedrichs in
/-- Real polarization in `L²(Ω, dV_g)`:
`2 Re ⟨x, y⟩ = ‖x‖² + ‖y‖² - ‖y - x‖²` for `L²` forms `x`, `y`. -/
private lemma gc_two_re_l2Inner_eq {n p q : ℕ} {S : C83.W9.Setting n} {x y : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) (hy : C83.W9.MemL2Form S y) :
    2 * (S.l2Inner x y).re = S.l2NormSq x + S.l2NormSq y - S.l2NormSq (y - x) := by
  have hyx : C83.W9.MemL2Form S (y - x) := setting_memL2Form_sub hy hx
  rw [← l2Inner_self_re hx, ← l2Inner_self_re hy, ← l2Inner_self_re hyx,
    setting_l2Inner_sub_left hy hx hyx, setting_l2Inner_sub_right hy hy hx,
    setting_l2Inner_sub_right hx hy hx, S.l2Inner_symm y x]
  simp only [Complex.sub_re, Complex.conj_re]
  ring

/-- Placeholder for lib-p10-kn-tanBesselFixedDeltaL2: at fixed `δ > 0`,
`T = locFormTanBessel S sys r δ m χ` maps `L²(Ω, dV_g)` forms to `L²(Ω, dV_g)` forms. -/
private lemma gc_locFormTanBessel_memL2Form {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    C83.W9.MemL2Form S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) :=
  by obtain ⟨C, -, h, -⟩ := Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_l2_package (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ; exact (h u hu).1

/-- Placeholder for lib-p10-kn-tanBesselFixedDeltaL2: at fixed `δ > 0`, the metric adjoint
`T* = tanBesselMetricAdjoint S sys r δ m χ` maps `L²(Ω, dV_g)` forms to `L²(Ω, dV_g)` forms. -/
private lemma gc_tanBesselMetricAdjoint_memL2Form {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : C83.W9.MemL2Form S u) :
    C83.W9.MemL2Form S (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ u) :=
  by obtain ⟨C, -, h, -⟩ := Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.tanBesselMetricAdjoint_l2_package (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ; exact (h u hu).1

/-- Placeholder for lib-p10-kn-tanBesselFixedDeltaL2: at fixed `δ > 0`, `T*` is continuous on
`L²(Ω, dV_g)`. -/
private lemma gc_tanBesselMetricAdjoint_l2_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q} (hv : ∀ j, C83.W9.MemL2Form S (v j))
    (hv₀ : C83.W9.MemL2Form S v₀)
    (hlim : Filter.Tendsto (fun j => S.l2NormSq (v j - v₀)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j => S.l2NormSq (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (v j) -
      CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ v₀)) Filter.atTop (𝓝 0) :=
  by
    obtain ⟨C, hC, h, hlin⟩ := Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.tanBesselMetricAdjoint_l2_package (p := p) (q := q)
      S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
    have hle : ∀ j, S.l2NormSq (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (v j) -
        CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ v₀) ≤ C * S.l2NormSq (v j - v₀) := by
      intro j
      rw [← l2NormSq_congr_ae (hlin (v j) v₀ (hv j) hv₀)]
      exact (h _ (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub (hv j) hv₀)).2
    refine squeeze_zero (fun j => S.l2NormSq_nonneg _) hle ?_
    simpa using hlim.const_mul C

/-- Placeholder for lib-p10-kn-tanBesselFixedDeltaL2: at fixed `δ > 0`, the tangential energy
`tanRegEnergy S sys t δ m χ` is continuous on `L²(Ω, dV_g)`. -/
private lemma gc_tanRegEnergy_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q} (hv : ∀ j, C83.W9.MemL2Form S (v j))
    (hv₀ : C83.W9.MemL2Form S v₀)
    (hlim : Filter.Tendsto (fun j => S.l2NormSq (v j - v₀)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j => tanRegEnergy S sys t δ m χ (v j)) Filter.atTop
      (𝓝 (tanRegEnergy S sys t δ m χ v₀)) :=
  by
    obtain ⟨C, hC, hle, htri⟩ := Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta.tanRegEnergy_fixedDelta_l2 (p := p) (q := q)
      S sys hU hU_sub hχ_cd hχ_cs hχ_sub t m hm hδ
    have hsymm : ∀ a b : PQForm n p q, S.l2NormSq (a - b) = S.l2NormSq (b - a) := by
      intro a b
      have hf : ∀ z, S.fiberNormSq z ((a - b) z) = S.fiberNormSq z ((b - a) z) := by
        intro z
        have hz : (a - b) z = (-1 : ℂ) • (b - a) z := by simp [Pi.sub_apply]
        rw [hz]
        unfold C83.W9.Setting.fiberNormSq C87.fiberMetricNormSq
        rw [C87.fiberMetricInner_smul_left, C87.fiberMetricInner_smul_right]
        simp
      unfold C83.W9.Setting.l2NormSq
      simp_rw [hf]
    have key : ∀ a b : PQForm n p q, C83.W9.MemL2Form S a → C83.W9.MemL2Form S b →
        Real.sqrt (tanRegEnergy S sys t δ m χ a) ≤
          Real.sqrt (tanRegEnergy S sys t δ m χ b) +
            Real.sqrt C * Real.sqrt (S.l2NormSq (a - b)) := by
      intro a b ha hb
      have hab := Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub ha hb
      have h1 := htri b (a - b) hb hab
      rw [add_sub_cancel] at h1
      have h2 : Real.sqrt (tanRegEnergy S sys t δ m χ (a - b)) ≤
          Real.sqrt C * Real.sqrt (S.l2NormSq (a - b)) := by
        rw [← Real.sqrt_mul hC]
        exact Real.sqrt_le_sqrt (hle _ hab)
      linarith
    have hd : ∀ j, ‖Real.sqrt (tanRegEnergy S sys t δ m χ (v j)) -
        Real.sqrt (tanRegEnergy S sys t δ m χ v₀)‖ ≤
          Real.sqrt C * Real.sqrt (S.l2NormSq (v j - v₀)) := by
      intro j
      have hk1 := key (v j) v₀ (hv j) hv₀
      have hk2 := key v₀ (v j) hv₀ (hv j)
      rw [hsymm v₀ (v j)] at hk2
      rw [Real.norm_eq_abs, abs_sub_le_iff]
      constructor <;> linarith
    have hz : Filter.Tendsto (fun j => Real.sqrt C * Real.sqrt (S.l2NormSq (v j - v₀)))
        Filter.atTop (𝓝 0) := by
      simpa using ((Real.continuous_sqrt.tendsto 0).comp hlim).const_mul (Real.sqrt C)
    have hsq : Filter.Tendsto (fun j => Real.sqrt (tanRegEnergy S sys t δ m χ (v j)))
        Filter.atTop (𝓝 (Real.sqrt (tanRegEnergy S sys t δ m χ v₀))) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun j => norm_nonneg _) hd hz)
    have h2 : ∀ w : PQForm n p q, Real.sqrt (tanRegEnergy S sys t δ m χ w) ^ 2 =
        tanRegEnergy S sys t δ m χ w := fun w =>
      Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ w)
    simpa only [h2] using hsq.pow 2

open Catlin.Standard.DbarTheory.W9Friedrichs in
private lemma gc_l2NormSq_neg {n p q : ℕ} {S : C83.W9.Setting n} {x : PQForm n p q}
    (hx : C83.W9.MemL2Form S x) : S.l2NormSq (-x) = S.l2NormSq x := by
  have hnx := setting_memL2Form_neg hx
  rw [← l2Inner_self_re hnx, ← l2Inner_self_re hx, ← neg_one_smul ℂ x, S.l2Inner_smul_left,
    S.l2Inner_smul_right]
  simp

open Catlin.Standard.DbarTheory.W9Friedrichs in
private lemma gc_tendsto_sub {n p q : ℕ} {S : C83.W9.Setting n}
    {x y : ℕ → PQForm n p q} {x₀ y₀ : PQForm n p q}
    (hx : ∀ j, C83.W9.MemL2Form S (x j)) (hy : ∀ j, C83.W9.MemL2Form S (y j))
    (hx₀ : C83.W9.MemL2Form S x₀) (hy₀ : C83.W9.MemL2Form S y₀)
    (hxl : Filter.Tendsto (fun j => S.l2NormSq (x j - x₀)) Filter.atTop (𝓝 0))
    (hyl : Filter.Tendsto (fun j => S.l2NormSq (y j - y₀)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j => S.l2NormSq ((x j - y j) - (x₀ - y₀))) Filter.atTop (𝓝 0) := by
  have hb : ∀ j, S.l2NormSq ((x j - y j) - (x₀ - y₀)) ≤
      2 * S.l2NormSq (x j - x₀) + 2 * S.l2NormSq (y j - y₀) := by
    intro j
    have h1 := setting_memL2Form_sub (hx j) hx₀
    have h2 := setting_memL2Form_sub (hy j) hy₀
    have heq : (x j - y j) - (x₀ - y₀) = (x j - x₀) + -(y j - y₀) := by abel
    rw [heq]
    calc _ ≤ 2 * S.l2NormSq (x j - x₀) + 2 * S.l2NormSq (-(y j - y₀)) :=
          l2NormSq_add_le h1 (setting_memL2Form_neg h2)
      _ = _ := by rw [gc_l2NormSq_neg h2]
  have hlim : Filter.Tendsto (fun j => 2 * S.l2NormSq (x j - x₀) + 2 * S.l2NormSq (y j - y₀))
      Filter.atTop (𝓝 0) := by
    simpa using (hxl.const_mul 2).add (hyl.const_mul 2)
  exact squeeze_zero (fun j => S.l2NormSq_nonneg _) hb hlim

open Catlin.Standard.DbarTheory.W9Friedrichs in
private lemma gc_tendsto_l2Inner {n p q : ℕ} {S : C83.W9.Setting n}
    {x y : ℕ → PQForm n p q} {x₀ y₀ : PQForm n p q}
    (hx : ∀ j, C83.W9.MemL2Form S (x j)) (hy : ∀ j, C83.W9.MemL2Form S (y j))
    (hx₀ : C83.W9.MemL2Form S x₀) (hy₀ : C83.W9.MemL2Form S y₀)
    (hxl : Filter.Tendsto (fun j => S.l2NormSq (x j - x₀)) Filter.atTop (𝓝 0))
    (hyl : Filter.Tendsto (fun j => S.l2NormSq (y j - y₀)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j => S.l2Inner (x j) (y j)) Filter.atTop (𝓝 (S.l2Inner x₀ y₀)) := by
  have hsplit : ∀ j, S.l2Inner (x j) (y j) =
      S.l2Inner (x j) y₀ + S.l2Inner (x j) (y j - y₀) := by
    intro j; rw [setting_l2Inner_sub_right (hx j) (hy j) hy₀]; ring
  have h1 : Filter.Tendsto (fun j => S.l2Inner (x j) y₀) Filter.atTop (𝓝 (S.l2Inner x₀ y₀)) :=
    setting_tendsto_l2Inner_left_of_tendsto_l2NormSq hx hx₀ hy₀ hxl
  have hsq : Filter.Tendsto (fun j => ‖S.l2Inner (x j) (y j - y₀)‖ ^ 2) Filter.atTop (𝓝 0) := by
    have hB : ∀ j, ‖S.l2Inner (x j) (y j - y₀)‖ ^ 2 ≤
        (2 * S.l2NormSq (x j - x₀) + 2 * S.l2NormSq x₀) * S.l2NormSq (y j - y₀) := by
      intro j
      have hd := setting_memL2Form_sub (hy j) hy₀
      have hxd := setting_memL2Form_sub (hx j) hx₀
      refine (setting_l2Inner_cauchySchwarz (hx j) hd).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (S.l2NormSq_nonneg _)
      have := l2NormSq_add_le hxd hx₀
      rwa [sub_add_cancel] at this
    have hlim : Filter.Tendsto
        (fun j => (2 * S.l2NormSq (x j - x₀) + 2 * S.l2NormSq x₀) * S.l2NormSq (y j - y₀))
        Filter.atTop (𝓝 0) := by
      simpa using ((hxl.const_mul 2).add_const (2 * S.l2NormSq x₀)).mul hyl
    exact squeeze_zero (fun j => by positivity) hB hlim
  have h2 : Filter.Tendsto (fun j => S.l2Inner (x j) (y j - y₀)) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at this
    refine this.congr fun j => ?_
    simp [Function.comp, Real.sqrt_sq (norm_nonneg _)]
  simpa [hsplit] using h1.add h2

private lemma gc_tendsto_l2NormSq {n p q : ℕ} {S : C83.W9.Setting n}
    {x : ℕ → PQForm n p q} {x₀ : PQForm n p q}
    (hx : ∀ j, C83.W9.MemL2Form S (x j)) (hx₀ : C83.W9.MemL2Form S x₀)
    (hxl : Filter.Tendsto (fun j => S.l2NormSq (x j - x₀)) Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j => S.l2NormSq (x j)) Filter.atTop (𝓝 (S.l2NormSq x₀)) := by
  have h := (Complex.continuous_re.tendsto _).comp (gc_tendsto_l2Inner hx hx hx₀ hx₀ hxl hxl)
  rw [← l2Inner_self_re hx₀]
  refine h.congr fun j => ?_
  simp [Function.comp, l2Inner_self_re (hx j)]

/-- Graph convergence gives `L²` convergence of each weak coordinate derivative. -/
private lemma gc_partial_tendsto {n p q : ℕ} {S : C83.W9.Setting n}
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q}
    (hv : ∀ j k, ∃ g, IsWeakCoordDeriv S k (v j) g) (hv₀ : ∀ k, ∃ g, IsWeakCoordDeriv S k v₀ g)
    (hlim : Filter.Tendsto (fun j => S.Q1Diag (v j - v₀) + gradL2NormSq S (v j - v₀))
      Filter.atTop (𝓝 0)) (k : Fin (2 * n)) :
    Filter.Tendsto (fun j => S.l2NormSq (partialDirWeak S (v j) k - partialDirWeak S v₀ k))
      Filter.atTop (𝓝 0) := by
  refine squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_) hlim
  rw [← l2NormSq_congr_ae (partialDirWeak_sub_ae k (hv j k) (hv₀ k))]
  have h1 : S.l2NormSq (partialDirWeak S (v j - v₀) k) ≤ gradL2NormSq S (v j - v₀) :=
    Finset.single_le_sum (f := fun k => S.l2NormSq (partialDirWeak S (v j - v₀) k))
      (fun k _ => S.l2NormSq_nonneg _) (Finset.mem_univ k)
  linarith [Q1Diag_nonneg S (v j - v₀)]

/-- Graph convergence gives `L²` convergence of `u`, `∂̄u` and `∂̄*u`. -/
private lemma gc_domQ_tendsto {n p q : ℕ} {S : C83.W9.Setting n} (hq1 : 1 ≤ q)
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q}
    (hv : ∀ j, v j ∈ C83.W9.DomQ S p q) (hv₀ : v₀ ∈ C83.W9.DomQ S p q)
    (hlim : Filter.Tendsto (fun j => S.Q1Diag (v j - v₀) + gradL2NormSq S (v j - v₀))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j => S.l2NormSq (v j - v₀)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun j => S.l2NormSq (S.weakDbar (v j) - S.weakDbar v₀)) Filter.atTop (𝓝 0) ∧
    Filter.Tendsto (fun j => S.l2NormSq (S.dbarStar (v j) - S.dbarStar v₀)) Filter.atTop (𝓝 0) := by
  have hQ : ∀ j, S.l2NormSq (S.weakDbar (v j - v₀)) + S.l2NormSq (S.dbarStar (v j - v₀)) +
      S.l2NormSq (v j - v₀) ≤ S.Q1Diag (v j - v₀) + gradL2NormSq S (v j - v₀) := by
    intro j
    have := gradL2NormSq_nonneg S (v j - v₀)
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    linarith
  have hn1 := fun j => S.l2NormSq_nonneg (S.weakDbar (v j - v₀))
  have hn2 := fun j => S.l2NormSq_nonneg (S.dbarStar (v j - v₀))
  have hn3 := fun j => S.l2NormSq_nonneg (v j - v₀)
  refine ⟨squeeze_zero hn3 (fun j => by linarith [hQ j, hn1 j, hn2 j]) hlim,
    squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_) hlim,
    squeeze_zero (fun j => S.l2NormSq_nonneg _) (fun j => ?_) hlim⟩
  · rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hv j).1 hv₀.1)]
    linarith [hQ j, hn2 j, hn3 j]
  · rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hv j).2 hv₀.2)]
    linarith [hQ j, hn1 j, hn3 j]

section GradClosureGraphContinuity

open private Q1Diag_sub_le gradL2NormSq_sub_le gradL2NormSq_congr_ae exists_l2Limit_of_cauchy_bound
  from Catlin.Standard.FourierSobolev.KN.RegEll.Comm.K1

private lemma gc_Q1Diag_congr_ae {n p q : ℕ} {S : C83.W9.Setting n} (hq1 : 1 ≤ q)
    {u₁ u₂ : PQForm n p q} (hu : u₁ =ᵐ[S.dVg.restrict S.Ω] u₂) (h₁ : u₁ ∈ C83.W9.DomQ S p q) :
    S.Q1Diag u₁ = S.Q1Diag u₂ := by
  unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
  rw [l2NormSq_congr_ae (weakDbar_congr_ae hu h₁.1),
    l2NormSq_congr_ae (dbarStar_congr_ae hq1 hu h₁.2),
    l2NormSq_congr_ae hu]

private lemma gc_inSmoothH1Closure_sub {n p q : ℕ} {S : C83.W9.Setting n}
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {u v : PQForm n p q} (hu : InSmoothH1Closure S p q u) (hv : InSmoothH1Closure S p q v) :
    InSmoothH1Closure S p q (u - v) := by
  obtain ⟨hu_dom, hu_gr, φu, hφu_sm, hφu_lim⟩ := hu
  obtain ⟨hv_dom, hv_gr, φv, hφv_sm, hφv_lim⟩ := hv
  refine ⟨mem_domQ_sub hq1 hu_dom hv_dom, fun k => ?_, fun j => φu j - φv j,
    fun j => smoothDomQ_sub (hφu_sm j) (hφv_sm j), ?_⟩
  · obtain ⟨gu, hgu⟩ := hu_gr k
    obtain ⟨gv, hgv⟩ := hv_gr k
    exact ⟨gu - gv, isWeakCoordDeriv_sub k hgu hgv⟩
  · have hbd : ∀ j, S.Q1Diag ((φu j - φv j) - (u - v)) +
        gradL2NormSq S ((φu j - φv j) - (u - v)) ≤
        2 * (S.Q1Diag (φu j - u) + gradL2NormSq S (φu j - u)) +
          2 * (S.Q1Diag (φv j - v) + gradL2NormSq S (φv j - v)) := by
      intro j
      have heq : (φu j - φv j) - (u - v) = (φu j - u) - (φv j - v) := by abel
      rw [heq]
      have hφu_c := inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn (hφu_sm j)
      have hφv_c := inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn (hφv_sm j)
      have h1_dom : φu j - u ∈ C83.W9.DomQ S p q := mem_domQ_sub hq1 hφu_c.1 hu_dom
      have h2_dom : φv j - v ∈ C83.W9.DomQ S p q := mem_domQ_sub hq1 hφv_c.1 hv_dom
      have h1_gr : ∀ k, ∃ g, IsWeakCoordDeriv S k (φu j - u) g := fun k => by
        obtain ⟨g1, hg1⟩ := hφu_c.2.1 k; obtain ⟨g2, hg2⟩ := hu_gr k
        exact ⟨g1 - g2, isWeakCoordDeriv_sub k hg1 hg2⟩
      have h2_gr : ∀ k, ∃ g, IsWeakCoordDeriv S k (φv j - v) g := fun k => by
        obtain ⟨g1, hg1⟩ := hφv_c.2.1 k; obtain ⟨g2, hg2⟩ := hv_gr k
        exact ⟨g1 - g2, isWeakCoordDeriv_sub k hg1 hg2⟩
      have hQ := Q1Diag_sub_le hq1 h1_dom h2_dom
      have hG := gradL2NormSq_sub_le h1_gr h2_gr
      linarith
    have hlim_rhs : Filter.Tendsto (fun j =>
        2 * (S.Q1Diag (φu j - u) + gradL2NormSq S (φu j - u)) +
          2 * (S.Q1Diag (φv j - v) + gradL2NormSq S (φv j - v))) Filter.atTop (𝓝 0) := by
      simpa using (hφu_lim.const_mul 2).add (hφv_lim.const_mul 2)
    exact squeeze_zero (fun j => add_nonneg (Q1Diag_nonneg S _) (gradL2NormSq_nonneg S _))
      hbd hlim_rhs

/-- Lifts a fixed-`δ` `H¹`-graph bound on `SmoothDomQ` (plus `L²` boundedness, a.e. linearity, and
preservation of `SmoothDomQ` / `InSmoothH1Closure`) to `H¹`-graph continuity on `InSmoothH1Closure`. -/
private lemma gc_graph_tendsto_of_smooth_bound {n p q : ℕ} (S : C83.W9.Setting n)
    (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    (Op : PQForm n p q → PQForm n p q)
    (hOp_sm : ∀ ψ ∈ SmoothDomQ S p q, Op ψ ∈ SmoothDomQ S p q)
    (hOp_cl : ∀ w, InSmoothH1Closure S p q w → InSmoothH1Closure S p q (Op w))
    {C₀ C : ℝ} (hC₀ : 0 ≤ C₀) (hC : 0 ≤ C)
    (hOp_l2 : ∀ w, C83.W9.MemL2Form S w → C83.W9.MemL2Form S (Op w) ∧ S.l2NormSq (Op w) ≤ C₀ * S.l2NormSq w)
    (hOp_lin : ∀ a b, C83.W9.MemL2Form S a → C83.W9.MemL2Form S b →
      Op (a - b) =ᵐ[S.dVg.restrict S.Ω] Op a - Op b)
    (hOp_gr : ∀ ψ ∈ SmoothDomQ S p q,
      S.Q1Diag (Op ψ) + gradL2NormSq S (Op ψ) ≤ C * (S.Q1Diag ψ + gradL2NormSq S ψ))
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q}
    (hv : ∀ j, InSmoothH1Closure S p q (v j)) (hv₀ : InSmoothH1Closure S p q v₀)
    (hlim : Filter.Tendsto (fun j => S.Q1Diag (v j - v₀) + gradL2NormSq S (v j - v₀))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j => S.Q1Diag (Op (v j) - Op v₀) + gradL2NormSq S (Op (v j) - Op v₀))
      Filter.atTop (𝓝 0) := by
  -- Step 1: extend the graph bound from `SmoothDomQ` to all `w ∈ InSmoothH1Closure`.
  have hbound_cl : ∀ w : PQForm n p q, InSmoothH1Closure S p q w →
      S.Q1Diag (Op w) + gradL2NormSq S (Op w) ≤ C * (S.Q1Diag w + gradL2NormSq S w) := by
    intro w hw
    obtain ⟨φ, hφ_sm, hφ_lim⟩ := hw.2.2
    let ψ : ℕ → PQForm n p q := fun j => Op (φ j)
    have hφ_c : ∀ j, InSmoothH1Closure S p q (φ j) := fun j =>
      inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn (hφ_sm j)
    have hψ_sm : ∀ j, ψ j ∈ SmoothDomQ S p q := fun j => hOp_sm (φ j) (hφ_sm j)
    have hψ_c : ∀ j, InSmoothH1Closure S p q (ψ j) := fun j =>
      inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn (hψ_sm j)
    have hOpw_c : InSmoothH1Closure S p q (Op w) := hOp_cl w hw
    let E : ℕ → ℝ := fun j => S.Q1Diag (φ j - w) + gradL2NormSq S (φ j - w)
    -- Cauchy bound on `ψ i - ψ j` in `Q₁ + ‖∇·‖²`.
    have hcau_ψ : ∀ i j, S.Q1Diag (ψ i - ψ j) + gradL2NormSq S (ψ i - ψ j) ≤
        (2 * C) * (E i + E j) := by
      intro i j
      have hφij_sm : φ i - φ j ∈ SmoothDomQ S p q := smoothDomQ_sub (hφ_sm i) (hφ_sm j)
      have hφij_c := inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn hφij_sm
      have hOp_ij_c := inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn (hOp_sm _ hφij_sm)
      have hae : Op (φ i - φ j) =ᵐ[S.dVg.restrict S.Ω] ψ i - ψ j :=
        hOp_lin (φ i) (φ j) (memL2Form_of_inSmoothH1Closure (hφ_c i))
          (memL2Form_of_inSmoothH1Closure (hφ_c j))
      rw [← gc_Q1Diag_congr_ae hq1 hae hOp_ij_c.1, ← gradL2NormSq_congr_ae hae hOp_ij_c.2.1]
      refine (hOp_gr _ hφij_sm).trans ?_
      have heq : φ i - φ j = (φ i - w) - (φ j - w) := by abel
      rw [heq]
      have h1_dom : φ i - w ∈ C83.W9.DomQ S p q := mem_domQ_sub hq1 (hφ_c i).1 hw.1
      have h2_dom : φ j - w ∈ C83.W9.DomQ S p q := mem_domQ_sub hq1 (hφ_c j).1 hw.1
      have h1_gr : ∀ k, ∃ g, IsWeakCoordDeriv S k (φ i - w) g := fun k => by
        obtain ⟨g1, hg1⟩ := (hφ_c i).2.1 k; obtain ⟨g2, hg2⟩ := hw.2.1 k
        exact ⟨g1 - g2, isWeakCoordDeriv_sub k hg1 hg2⟩
      have h2_gr : ∀ k, ∃ g, IsWeakCoordDeriv S k (φ j - w) g := fun k => by
        obtain ⟨g1, hg1⟩ := (hφ_c j).2.1 k; obtain ⟨g2, hg2⟩ := hw.2.1 k
        exact ⟨g1 - g2, isWeakCoordDeriv_sub k hg1 hg2⟩
      have hQ := Q1Diag_sub_le hq1 h1_dom h2_dom
      have hG := gradL2NormSq_sub_le h1_gr h2_gr
      have hsum : S.Q1Diag ((φ i - w) - (φ j - w)) + gradL2NormSq S ((φ i - w) - (φ j - w)) ≤
          2 * (E i + E j) := by dsimp only [E]; linarith
      calc C * (S.Q1Diag ((φ i - w) - (φ j - w)) + gradL2NormSq S ((φ i - w) - (φ j - w)))
          ≤ C * (2 * (E i + E j)) := mul_le_mul_of_nonneg_left hsum hC
        _ = (2 * C) * (E i + E j) := by ring
    -- `ψ j → Op w` in `L²`.
    have hψ_l2_lim : Filter.Tendsto (fun j => S.l2NormSq (ψ j - Op w)) Filter.atTop (𝓝 0) := by
      have hle : ∀ j, S.l2NormSq (ψ j - Op w) ≤ C₀ * E j := by
        intro j
        have hae := hOp_lin (φ j) w (memL2Form_of_inSmoothH1Closure (hφ_c j))
          (memL2Form_of_inSmoothH1Closure hw)
        rw [← l2NormSq_congr_ae hae]
        have h1 := (hOp_l2 (φ j - w) (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
          (memL2Form_of_inSmoothH1Closure (hφ_c j)) (memL2Form_of_inSmoothH1Closure hw))).2
        have h2 : S.l2NormSq (φ j - w) ≤ E j := by
          have := l2NormSq_le_Q1Diag S (φ j - w)
          have := gradL2NormSq_nonneg S (φ j - w)
          dsimp only [E]; linarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hC₀)
      exact squeeze_zero (fun j => S.l2NormSq_nonneg _) hle (by simpa using hφ_lim.const_mul C₀)
    have hψ_norm_lim : Filter.Tendsto (fun j => S.l2Norm (ψ j - Op w)) Filter.atTop (𝓝 0) := by
      have h := (Real.continuous_sqrt.tendsto 0).comp hψ_l2_lim
      rw [Real.sqrt_zero] at h
      exact h
    -- Cauchy limits for `∂̄(ψ j)`, `∂̄*(ψ j)`, and `∂_k(ψ j)`, identified with those of `Op w`.
    have hψ_mem := fun j => memL2Form_weakDbar_of_domQ (hψ_c j).1
    have hOpw_mem := memL2Form_weakDbar_of_domQ hOpw_c.1
    obtain ⟨g, hg_l2, hg_norm, hg_sq⟩ := exists_l2Limit_of_cauchy_bound S
      (fun j => S.weakDbar (ψ j)) (fun j => (hψ_mem j).2.1) E hφ_lim (2 * C) (by linarith) fun i j => by
        rw [← l2NormSq_congr_ae (weakDbar_sub_ae (hψ_c i).1.1 (hψ_c j).1.1)]
        have hle : S.l2NormSq (S.weakDbar (ψ i - ψ j)) ≤ S.Q1Diag (ψ i - ψ j) + gradL2NormSq S (ψ i - ψ j) := by
          unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
          linarith [S.l2NormSq_nonneg (S.dbarStar (ψ i - ψ j)), S.l2NormSq_nonneg (ψ i - ψ j),
            gradL2NormSq_nonneg S (ψ i - ψ j)]
        exact hle.trans (hcau_ψ i j)
    have hdb_eq : S.weakDbar (Op w) =ᵐ[S.dVg.restrict S.Ω] g :=
      weakDbar_eq_ae_of_isWeakDbar (isWeakDbar_tendsto (fun j => S.weakDbar_spec (hψ_c j).1.1)
        hOpw_mem.1 hg_l2 hψ_norm_lim hg_norm)
    have hdb_lim : Filter.Tendsto (fun j => S.l2NormSq (S.weakDbar (ψ j) - S.weakDbar (Op w)))
        Filter.atTop (𝓝 0) :=
      hg_sq.congr fun j => l2NormSq_congr_ae (Filter.EventuallyEq.sub Filter.EventuallyEq.rfl hdb_eq.symm)
    obtain ⟨s, hs_l2, hs_norm, hs_sq⟩ := exists_l2Limit_of_cauchy_bound S
      (fun j => S.dbarStar (ψ j)) (fun j => (hψ_mem j).2.2) E hφ_lim (2 * C) (by linarith) fun i j => by
        rw [← l2NormSq_congr_ae (dbarStar_sub_ae hq1 (hψ_c i).1.2 (hψ_c j).1.2)]
        have hle : S.l2NormSq (S.dbarStar (ψ i - ψ j)) ≤ S.Q1Diag (ψ i - ψ j) + gradL2NormSq S (ψ i - ψ j) := by
          unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
          linarith [S.l2NormSq_nonneg (S.weakDbar (ψ i - ψ j)), S.l2NormSq_nonneg (ψ i - ψ j),
            gradL2NormSq_nonneg S (ψ i - ψ j)]
        exact hle.trans (hcau_ψ i j)
    have hds_eq : S.dbarStar (Op w) =ᵐ[S.dVg.restrict S.Ω] s :=
      dbarStar_eq_ae_of_isDbarStar (isDbarStar_tendsto hq1 hqn (fun j => S.dbarStar_spec (hψ_c j).1.2)
        hOpw_mem.1 hs_l2 hψ_norm_lim hs_norm)
    have hds_lim : Filter.Tendsto (fun j => S.l2NormSq (S.dbarStar (ψ j) - S.dbarStar (Op w)))
        Filter.atTop (𝓝 0) :=
      hs_sq.congr fun j => l2NormSq_congr_ae (Filter.EventuallyEq.sub Filter.EventuallyEq.rfl hds_eq.symm)
    have hpk_lim : ∀ k : Fin (2 * n), Filter.Tendsto
        (fun j => S.l2NormSq (partialDirWeak S (ψ j) k - partialDirWeak S (Op w) k))
        Filter.atTop (𝓝 0) := by
      intro k
      obtain ⟨hk, hk_l2, hk_norm, hk_sq⟩ := exists_l2Limit_of_cauchy_bound S
        (fun j => partialDirWeak S (ψ j) k) (fun j => partialDirWeak_memL2 S (ψ j) k) E hφ_lim
        (2 * C) (by linarith) fun i j => by
          rw [← l2NormSq_congr_ae (partialDirWeak_sub_ae k ((hψ_c i).2.1 k) ((hψ_c j).2.1 k))]
          have hsingle : S.l2NormSq (partialDirWeak S (ψ i - ψ j) k) ≤ gradL2NormSq S (ψ i - ψ j) :=
            Finset.single_le_sum (f := fun k' => S.l2NormSq (partialDirWeak S (ψ i - ψ j) k'))
              (fun k' _ => S.l2NormSq_nonneg _) (Finset.mem_univ k)
          exact (le_add_of_nonneg_left (Q1Diag_nonneg S _)).trans' hsingle |>.trans (hcau_ψ i j)
      have hk_eq : partialDirWeak S (Op w) k =ᵐ[S.dVg.restrict S.Ω] hk :=
        partialDirWeak_eq_ae_of_isWeakCoordDeriv k
          (isWeakCoordDeriv_tendsto k (fun j => hasWeakCoordDeriv_exists k ((hψ_c j).2.1 k))
            hOpw_mem.1 hk_l2 hψ_norm_lim hk_norm)
      exact hk_sq.congr fun j =>
        l2NormSq_congr_ae (Filter.EventuallyEq.sub Filter.EventuallyEq.rfl hk_eq.symm)
    -- Pass to the limit in `Q₁(ψ j) + ‖∇(ψ j)‖² ≤ C (Q₁(φ j) + ‖∇(φ j)‖²)`.
    have hLHS_lim : Filter.Tendsto (fun j => S.Q1Diag (ψ j) + gradL2NormSq S (ψ j))
        Filter.atTop (𝓝 (S.Q1Diag (Op w) + gradL2NormSq S (Op w))) := by
      have hQ : Filter.Tendsto (fun j => S.Q1Diag (ψ j)) Filter.atTop (𝓝 (S.Q1Diag (Op w))) := by
        unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
        exact ((gc_tendsto_l2NormSq (fun j => (hψ_mem j).2.1) hOpw_mem.2.1 hdb_lim).add
          (gc_tendsto_l2NormSq (fun j => (hψ_mem j).2.2) hOpw_mem.2.2 hds_lim)).add
          (gc_tendsto_l2NormSq (fun j => (hψ_mem j).1) hOpw_mem.1 hψ_l2_lim)
      have hG : Filter.Tendsto (fun j => gradL2NormSq S (ψ j)) Filter.atTop (𝓝 (gradL2NormSq S (Op w))) := by
        unfold gradL2NormSq
        exact tendsto_finsetSum Finset.univ fun k _ =>
          gc_tendsto_l2NormSq (fun j => partialDirWeak_memL2 S (ψ j) k)
            (partialDirWeak_memL2 S (Op w) k) (hpk_lim k)
      exact hQ.add hG
    obtain ⟨h0φ, hdbφ, hdsφ⟩ := gc_domQ_tendsto hq1 (fun j => (hφ_c j).1) hw.1 hφ_lim
    have hφ_mem := fun j => memL2Form_weakDbar_of_domQ (hφ_c j).1
    have hw_mem := memL2Form_weakDbar_of_domQ hw.1
    have hRHS_lim : Filter.Tendsto (fun j => C * (S.Q1Diag (φ j) + gradL2NormSq S (φ j)))
        Filter.atTop (𝓝 (C * (S.Q1Diag w + gradL2NormSq S w))) := by
      have hQ : Filter.Tendsto (fun j => S.Q1Diag (φ j)) Filter.atTop (𝓝 (S.Q1Diag w)) := by
        unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
        exact ((gc_tendsto_l2NormSq (fun j => (hφ_mem j).2.1) hw_mem.2.1 hdbφ).add
          (gc_tendsto_l2NormSq (fun j => (hφ_mem j).2.2) hw_mem.2.2 hdsφ)).add
          (gc_tendsto_l2NormSq (fun j => (hφ_mem j).1) hw_mem.1 h0φ)
      have hG : Filter.Tendsto (fun j => gradL2NormSq S (φ j)) Filter.atTop (𝓝 (gradL2NormSq S w)) := by
        unfold gradL2NormSq
        exact tendsto_finsetSum Finset.univ fun k _ =>
          gc_tendsto_l2NormSq (fun j => partialDirWeak_memL2 S (φ j) k)
            (partialDirWeak_memL2 S w k) (gc_partial_tendsto (fun j => (hφ_c j).2.1) hw.2.1 hφ_lim k)
      exact (hQ.add hG).const_mul C
    exact le_of_tendsto_of_tendsto' hLHS_lim hRHS_lim fun j => hOp_gr (φ j) (hφ_sm j)
  -- Step 2: deduce `H¹`-graph continuity from `hbound_cl` + a.e. linearity + `squeeze_zero`.
  have hle : ∀ j, S.Q1Diag (Op (v j) - Op v₀) + gradL2NormSq S (Op (v j) - Op v₀) ≤
      C * (S.Q1Diag (v j - v₀) + gradL2NormSq S (v j - v₀)) := by
    intro j
    have hsub_c := gc_inSmoothH1Closure_sub hp hq1 hqn (hv j) hv₀
    have hOp_sub_c := hOp_cl (v j - v₀) hsub_c
    have hae := hOp_lin (v j) v₀ (memL2Form_of_inSmoothH1Closure (hv j))
      (memL2Form_of_inSmoothH1Closure hv₀)
    rw [← gc_Q1Diag_congr_ae hq1 hae hOp_sub_c.1, ← gradL2NormSq_congr_ae hae hOp_sub_c.2.1]
    exact hbound_cl (v j - v₀) hsub_c
  exact squeeze_zero (fun j => add_nonneg (Q1Diag_nonneg S _) (gradL2NormSq_nonneg S _)) hle
    (by simpa using hlim.const_mul C)

/-- Fixed-`δ` continuity of `T = locFormTanBessel S sys r δ m χ` in the `H¹`-graph norm
`Q₁ + ‖∇·‖²` on the smooth-`H¹` closure. -/
private lemma gc_locFormTanBessel_graph_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q} (hv : ∀ j, InSmoothH1Closure S p q (v j))
    (hv₀ : InSmoothH1Closure S p q v₀)
    (hlim : Filter.Tendsto (fun j => S.Q1Diag (v j - v₀) + gradL2NormSq S (v j - v₀))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j =>
      S.Q1Diag (TangentialBesselOp.locFormTanBessel S sys r δ m χ (v j) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ v₀) +
        gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χ (v j) -
          TangentialBesselOp.locFormTanBessel S sys r δ m χ v₀)) Filter.atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hL2, hlin⟩ :=
    Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_l2_package
      (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨Cq, hCq, hQ1⟩ :=
    Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.locFormTanBessel_q1_bound
      (p := p) (q := q) S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨Cg, hCg, hGr⟩ :=
    Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaGrad.locFormTanBessel_grad_bound
      (p := p) (q := q) S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  refine gc_graph_tendsto_of_smooth_bound S hp hq1 hqn
    (TangentialBesselOp.locFormTanBessel S sys r δ m χ)
    (fun _ hψ => locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hψ)
    (fun _ hw => locFormTanBessel_inSmoothH1Closure S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hw)
    hC₀ (add_nonneg hCq hCg) hL2 hlin (fun ψ hψ => ?_) hv hv₀ hlim
  have h1 := hQ1 ψ hψ
  have h2 := hGr ψ hψ
  have h3 := l2NormSq_le_Q1Diag S ψ
  have h4 := Q1Diag_nonneg S ψ
  have h5 := gradL2NormSq_nonneg S ψ
  nlinarith

/-- Fixed-`δ` continuity of `T* = tanBesselMetricAdjoint S sys r δ m χ` in the `H¹`-graph norm
`Q₁ + ‖∇·‖²` on the smooth-`H¹` closure. -/
private lemma gc_tanBesselMetricAdjoint_graph_tendsto {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {v : ℕ → PQForm n p q} {v₀ : PQForm n p q} (hv : ∀ j, InSmoothH1Closure S p q (v j))
    (hv₀ : InSmoothH1Closure S p q v₀)
    (hlim : Filter.Tendsto (fun j => S.Q1Diag (v j - v₀) + gradL2NormSq S (v j - v₀))
      Filter.atTop (𝓝 0)) :
    Filter.Tendsto (fun j =>
      S.Q1Diag (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (v j) -
          CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ v₀) +
        gradL2NormSq S (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (v j) -
          CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ v₀)) Filter.atTop (𝓝 0) := by
  obtain ⟨C₀, hC₀, hL2, hlin⟩ :=
    Catlin.Standard.FourierSobolev.KN.TanBesselFixedDelta.tanBesselMetricAdjoint_l2_package
      (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  obtain ⟨-, hsm, ⟨Cq, hCq, hQ1⟩, ⟨Cg, hCg, hGr⟩⟩ :=
    Catlin.Standard.FourierSobolev.KN.TanBesselFixedDeltaGrad.tanBessel_fixedDelta_h1_grad_package
      (p := p) (q := q) S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r m hm hδ
  refine gc_graph_tendsto_of_smooth_bound S hp hq1 hqn
    (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ) hsm
    (fun _ hw => tanBesselMetricAdjoint_inSmoothH1Closure S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hw)
    hC₀ (add_nonneg hCq hCg) hL2 hlin (fun ψ hψ => ?_) hv hv₀ hlim
  have h1 := hQ1 ψ hψ
  have h2 := hGr ψ hψ
  have h3 := l2NormSq_le_Q1Diag S ψ
  have h4 := Q1Diag_nonneg S ψ
  have h5 := gradL2NormSq_nonneg S ψ
  nlinarith

end GradClosureGraphContinuity

section GradClosureSmoothPairing

open private measurableSet_halfSpaceOpen measurePreserving_cnToChartCLE isAddHaar_chartSpace
  frameMatrix_det_ne_zero coeffIJ_ofCoeff_pqForm coeffIJ_smul_at coeffIJ_zero_at coeffIJ_congr_at
  ofCoeff_pqForm_eq_zero_at continuousOn_kappa memLp_tildeCoeff_of_compact_cutoff
  memLp_tanBesselL2_halfSpace memLp_conj memLp_mul_bounded SliceCCInfOnHalfSpace
  sliceCCInf_of_contDiff_hasCompactSupport sliceCCInf_mul_contDiff sliceCCInf_add sliceCCInf_sub
  sliceCCInf_sum memLp_sum tanBesselL2_eq_of_eqOn_halfSpace
  partialChart_tanBesselL2_of_schwartz_eqOn tanBesselL2_add_halfSpace tanBesselL2_sum_halfSpace
  tanBesselL2_const_mul_halfSpace tanBesselL2_slice_props tangentialMultFn_eq_fourierInvHat
  T_tan memLp_T_tan T_tan_add_halfSpace T_tan_sum_halfSpace normSqH normSqH_nonneg
  normSqH_congr_halfSpace normSqH_add_le normSqH_sum_le toReal_tanBesselL2_halfSpace_mono_le
  toReal_tanBesselL2_halfSpace_mul_le toReal_inner_halfSpace_ratio_mul_tanBessel
  toReal_inner_halfSpace_ratio_comm_tanBessel contDiff_cutoff_chart partialChart_mul_leibniz
  pairing_partialChart_comm_Gtot_le q1_T_tan_ccInf_schwartz_lift q1_tildeCoeff_compact_schwartz_lift
  q1_tildeCoeff_tanBesselL2_lintegral_eq q1_tanBessel_chart_coeffs_match
  from Catlin.Standard.FourierSobolev.KN.CommutatorQ1

/-- `tanRegEnergy` is invariant under a.e. equality on `S.Ω` (wrt `S.dVg.restrict S.Ω`). -/
private lemma gc_tanRegEnergy_congr_ae {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ)
    (hχ_sub : tsupport χ ⊆ U) (t : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : t ≤ (2 * m : ℝ))
    {u v : PQForm n p q} (hu : C83.W9.MemL2Form S u) (hv : C83.W9.MemL2Form S v)
    (hae : u =ᵐ[S.dVg.restrict S.Ω] v) :
    tanRegEnergy S sys t δ m χ u = tanRegEnergy S sys t δ m χ v := by
  obtain ⟨C, hC, hle, htri⟩ :=
    Catlin.Standard.FourierSobolev.KN.TanRegEnergyFixedDelta.tanRegEnergy_fixedDelta_l2
      (p := p) (q := q) S sys hU hU_sub hχ_cd hχ_cs hχ_sub t m hm hδ
  have hsub_ae : u - v =ᵐ[S.dVg.restrict S.Ω] (0 : PQForm n p q) := by
    filter_upwards [hae] with z hz
    simp [Pi.sub_apply, hz]
  have hsub_ae' : v - u =ᵐ[S.dVg.restrict S.Ω] (0 : PQForm n p q) := by
    filter_upwards [hae] with z hz
    simp [Pi.sub_apply, hz]
  have hzero : S.l2NormSq (0 : PQForm n p q) = 0 := by
    unfold C83.W9.Setting.l2NormSq C83.W9.Setting.fiberNormSq C87.fiberMetricNormSq
    simp
  have h1 : Real.sqrt (tanRegEnergy S sys t δ m χ u) ≤
      Real.sqrt (tanRegEnergy S sys t δ m χ v) := by
    have hab := Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hu hv
    have htri1 := htri v (u - v) hv hab
    rw [add_sub_cancel] at htri1
    have h0 : tanRegEnergy S sys t δ m χ (u - v) = 0 := by
      have hle0 := hle (u - v) hab
      rw [l2NormSq_congr_ae hsub_ae, hzero, mul_zero] at hle0
      exact le_antisymm hle0 (tanRegEnergy_nonneg S sys t δ m χ _)
    rw [h0, Real.sqrt_zero, add_zero] at htri1
    exact htri1
  have h2 : Real.sqrt (tanRegEnergy S sys t δ m χ v) ≤
      Real.sqrt (tanRegEnergy S sys t δ m χ u) := by
    have hba := Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub hv hu
    have htri2 := htri u (v - u) hu hba
    rw [add_sub_cancel] at htri2
    have h0 : tanRegEnergy S sys t δ m χ (v - u) = 0 := by
      have hle0 := hle (v - u) hba
      rw [l2NormSq_congr_ae hsub_ae', hzero, mul_zero] at hle0
      exact le_antisymm hle0 (tanRegEnergy_nonneg S sys t δ m χ _)
    rw [h0, Real.sqrt_zero, add_zero] at htri2
    exact htri2
  have hsq := congrArg (· ^ 2) (le_antisymm h1 h2)
  rwa [Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ u),
    Real.sq_sqrt (tanRegEnergy_nonneg S sys t δ m χ v)] at hsq

/-- Standard basis expansion in `C87.ChartSpace n` (`1 ≤ n`). -/
private lemma gc_chart_basis_decomp {n : ℕ} (hn : 1 ≤ n) (v : C87.ChartSpace n) :
    v = ∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v) • C87.chartBasisVec n μ := by
  ext i
  · simp only [Prod.fst_sum, Prod.smul_fst]
    change v.1.ofLp i = (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v) • (C87.chartBasisVec n μ).1).ofLp i
    have hsum : (∑ μ : Fin (2 * n), (C87.chartCoordCLM n μ v) • (C87.chartBasisVec n μ).1).ofLp i =
        ∑ μ : Fin (2 * n), C87.chartCoordCLM n μ v * ((C87.chartBasisVec n μ).1).ofLp i := by
      simp [WithLp.ofLp_sum, Finset.sum_apply]
    rw [hsum]
    have hi : i.1 < 2 * n := by omega
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp [C87.chartCoordCLM, C87.chartBasisVec, i.isLt]
    · intro μ _ hμ
      by_cases hlt : μ.1 < 2 * n - 1
      · have hne : (⟨μ.1, hlt⟩ : Fin (2 * n - 1)) ≠ i := by
          intro heq; apply hμ; exact Fin.ext (congrArg (fun x : Fin (2 * n - 1) => x.1) heq)
        simp [C87.chartBasisVec, hlt, hne.symm]
      · simp [C87.chartBasisVec, hlt]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul]
    rw [Finset.sum_eq_single (C87.chartNormalIdx hn)]
    · simp [C87.chartNormalIdx, C87.chartCoordCLM, C87.chartBasisVec]
    · intro μ _ hμ
      have hlt : μ.1 < 2 * n - 1 := by
        have hlt2 := μ.isLt
        have hne : μ.1 ≠ 2 * n - 1 := fun h => hμ (Fin.ext h)
        omega
      simp [C87.chartBasisVec, hlt]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Standard real coordinate basis expansion in `Cn n`. -/
private lemma gc_cn_basis_decomp {n : ℕ} (w : Cn n) :
    w = ∑ j : Fin (2 * n), ((W9KohnNirenberg.cnRealEquiv n w).ofLp j) • coordVec n j := by
  apply (W9KohnNirenberg.cnRealEquiv n).injective
  rw [map_sum]
  ext j
  have h1 : (∑ i : Fin (2 * n), (W9KohnNirenberg.cnRealEquiv n)
      ((W9KohnNirenberg.cnRealEquiv n w).ofLp i • coordVec n i)).ofLp j =
      ∑ i : Fin (2 * n), (W9KohnNirenberg.cnRealEquiv n w).ofLp i *
        ((W9KohnNirenberg.cnRealEquiv n) (coordVec n i)).ofLp j := by
    simp [map_smul, WithLp.ofLp_sum, Finset.sum_apply]
  rw [h1]
  rw [Finset.sum_eq_single j]
  · simp [coordVec]
  · intro i _ hij
    simp [coordVec, hij.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Zero-extension of `(η : ℂ) * f` outside an open set `O` containing `tsupport η` is `C_c^∞`. -/
private lemma gc_contDiff_zeroExt_mul_cutoff {n : ℕ} {O : Set (C87.ChartSpace n)} (hO : IsOpen O)
    {η : C87.ChartSpace n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ O) {f : C87.ChartSpace n → ℂ} (hf : ContDiffOn ℝ ∞ f O) :
    let g : C87.ChartSpace n → ℂ := fun y => open Classical in if y ∈ O then (η y : ℂ) * f y else 0
    ContDiff ℝ ∞ g ∧ HasCompactSupport g := by
  classical
  intro g
  have hηC_cd : ContDiff ℝ ∞ (fun y => (η y : ℂ)) := Complex.ofRealCLM.contDiff.comp hη_cd
  let W : Set (C87.ChartSpace n) := (tsupport η)ᶜ
  have hW : IsOpen W := (isClosed_tsupport η).isOpen_compl
  have hcover : O ∪ W = Set.univ := by
    ext y
    by_cases hy : y ∈ tsupport η
    · simp [hη_sub hy]
    · simp [W, hy]
  have hcd : ContDiff ℝ ∞ g := by
    rw [← contDiffOn_univ, ← hcover]
    refine ((hO.union hW).contDiffOn_iff).mpr fun y hy => ?_
    rcases hy with hyO | hyW
    · have h1 : ContDiffOn ℝ ∞ (fun w => (η w : ℂ) * f w) O := hηC_cd.contDiffOn.mul hf
      exact ((h1.congr fun w hw => by simp [g, hw]).contDiffAt (hO.mem_nhds hyO)).contDiffWithinAt
    · have h1 : ContDiffOn ℝ ∞ (fun _ : C87.ChartSpace n => (0 : ℂ)) W := contDiffOn_const
      refine ((h1.congr fun w hw => ?_).contDiffAt (hW.mem_nhds hyW)).contDiffWithinAt
      have h0 : η w = 0 := image_eq_zero_of_notMem_tsupport hw
      by_cases hwO : w ∈ O <;> simp [g, hwO, h0]
  have hcs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun y hy => by
      by_contra hnot
      have h0 : η y = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hy
      by_cases hyO : y ∈ O <;> simp [g, hyO, h0]
  exact ⟨hcd, hcs⟩

/-- Real-valued zero-extension of `η * f` outside an open set `O` containing `tsupport η` is `C_c^∞`. -/
private lemma gc_contDiff_zeroExt_mul_cutoff_real {n : ℕ} {O : Set (C87.ChartSpace n)} (hO : IsOpen O)
    {η : C87.ChartSpace n → ℝ} (hη_cd : ContDiff ℝ ∞ η) (hη_cs : HasCompactSupport η)
    (hη_sub : tsupport η ⊆ O) {f : C87.ChartSpace n → ℝ} (hf : ContDiffOn ℝ ∞ f O) :
    let g : C87.ChartSpace n → ℝ := fun y => open Classical in if y ∈ O then η y * f y else 0
    ContDiff ℝ ∞ g ∧ HasCompactSupport g := by
  classical
  intro g
  let W : Set (C87.ChartSpace n) := (tsupport η)ᶜ
  have hW : IsOpen W := (isClosed_tsupport η).isOpen_compl
  have hcover : O ∪ W = Set.univ := by
    ext y
    by_cases hy : y ∈ tsupport η
    · simp [hη_sub hy]
    · simp [W, hy]
  have hcd : ContDiff ℝ ∞ g := by
    rw [← contDiffOn_univ, ← hcover]
    refine ((hO.union hW).contDiffOn_iff).mpr fun y hy => ?_
    rcases hy with hyO | hyW
    · have h1 : ContDiffOn ℝ ∞ (fun w => η w * f w) O := hη_cd.contDiffOn.mul hf
      exact ((h1.congr fun w hw => by simp only [g, hw, ↓reduceIte]).contDiffAt
        (hO.mem_nhds hyO)).contDiffWithinAt
    · have h1 : ContDiffOn ℝ ∞ (fun _ : C87.ChartSpace n => (0 : ℝ)) W := contDiffOn_const
      refine ((h1.congr fun w hw => ?_).contDiffAt (hW.mem_nhds hyW)).contDiffWithinAt
      have h0 : η w = 0 := image_eq_zero_of_notMem_tsupport hw
      by_cases hwO : w ∈ O <;> simp only [g, hwO, ↓reduceIte, h0, zero_mul]
  have hcs : HasCompactSupport g :=
    HasCompactSupport.of_support_subset_isCompact hη_cs.isCompact fun y hy => by
      by_contra hnot
      have h0 : η y = 0 := image_eq_zero_of_notMem_tsupport hnot
      apply hy
      by_cases hyO : y ∈ O <;> simp only [g, hyO, ↓reduceIte, h0, zero_mul]
  exact ⟨hcd, hcs⟩

/-- Frame-change matrix `M_{a,b}(z)` expressing `sys.coeffIJ u a z = ∑ b, M_{a,b}(z) * u_b(z)`. -/
private noncomputable def gc_frameCoeffMat {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (a b : FormIdx n p q) (z : Cn n) : ℂ :=
  ((C87.frameMatrix fun r => sys.L r z).submatrix b.1.toTuple a.1.toTuple).det *
    (((C87.frameMatrix fun r => sys.L r z).map conj).submatrix b.2.toTuple a.2.toTuple).det

/-- Inverse frame-change matrix expressing `u_b(z) = ∑ c, Minv_{b,c}(z) * sys.coeffIJ u c z`. -/
private noncomputable def gc_frameCoeffMatInv {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (b c : FormIdx n p q) (z : Cn n) : ℂ :=
  ((C87.frameMatrix fun r => sys.L r z)⁻¹.submatrix c.1.toTuple b.1.toTuple).det *
    (((C87.frameMatrix fun r => sys.L r z)⁻¹.map conj).submatrix c.2.toTuple b.2.toTuple).det

/-- Derivative matrix `∑ b, (∂_{x_k} M_{a,b}(z)) * Minv_{b,c}(z)` on `sys.Uc`. -/
private noncomputable def gc_frameDerivMat {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (k : Fin (2 * n)) (a c : FormIdx n p q) (z : Cn n) : ℂ :=
  ∑ b : FormIdx n p q, fderiv ℝ (gc_frameCoeffMat sys a b) z (coordVec n k) *
    gc_frameCoeffMatInv sys b c z

private lemma gc_contDiffOn_frameCoeffMat {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (a b : FormIdx n p q) :
    ContDiffOn ℝ ∞ (gc_frameCoeffMat sys a b) sys.Uc := by
  have hL : ∀ r c : Fin n,
      ContDiffOn ℝ ∞ (fun z => (C87.frameMatrix fun j => sys.L j z) r c) sys.Uc := fun r c =>
    (contDiffOn_piLp (𝕜 := ℝ) 2).mp (sys.smooth_L c) r
  have hL_conj : ∀ r c : Fin n,
      ContDiffOn ℝ ∞ (fun z => conj ((C87.frameMatrix fun j => sys.L j z) r c)) sys.Uc := fun r c =>
    Complex.conjCLE.contDiff.comp_contDiffOn (hL r c)
  have hdet1 : ContDiffOn ℝ ∞
      (fun z => ((C87.frameMatrix fun j => sys.L j z).submatrix b.1.toTuple a.1.toTuple).det) sys.Uc := by
    have heq : (fun z => ((C87.frameMatrix fun j => sys.L j z).submatrix b.1.toTuple a.1.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin p, (C87.frameMatrix fun j => sys.L j z) (b.1.toTuple (σ r)) (a.1.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hL _ _)
  have hdet2 : ContDiffOn ℝ ∞
      (fun z => (((C87.frameMatrix fun j => sys.L j z).map conj).submatrix b.2.toTuple a.2.toTuple).det) sys.Uc := by
    have heq : (fun z => (((C87.frameMatrix fun j => sys.L j z).map conj).submatrix b.2.toTuple a.2.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin q, conj ((C87.frameMatrix fun j => sys.L j z) (b.2.toTuple (σ r)) (a.2.toTuple r)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hL_conj _ _)
  exact hdet1.mul hdet2

private lemma gc_contDiffOn_frameCoeffMatInv {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (b c : FormIdx n p q) :
    ContDiffOn ℝ ∞ (gc_frameCoeffMatInv sys b c) sys.Uc := by
  have hdet : ∀ z ∈ sys.Uc, (C87.frameMatrix fun r => sys.L r z).det ≠ 0 :=
    fun z hz => frameMatrix_det_ne_zero sys hz
  have hco : ∀ r i : Fin n,
      ContDiffOn ℝ ∞ (fun z => (C87.frameMatrix fun j => sys.L j z)⁻¹ r i) sys.Uc := fun r i =>
    Catlin.Standard.Holomorphic.contDiffOn_dualCoframeAt sys.smooth_L hdet r i
  have hdet1 : ContDiffOn ℝ ∞
      (fun z => ((C87.frameMatrix fun j => sys.L j z)⁻¹.submatrix c.1.toTuple b.1.toTuple).det) sys.Uc := by
    have heq : (fun z => ((C87.frameMatrix fun j => sys.L j z)⁻¹.submatrix c.1.toTuple b.1.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin p), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin p, (C87.frameMatrix fun j => sys.L j z)⁻¹ (c.1.toTuple (σ r)) (b.1.toTuple r) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun r _ => hco _ _)
  have hdet2 : ContDiffOn ℝ ∞
      (fun z => (((C87.frameMatrix fun j => sys.L j z)⁻¹.map conj).submatrix c.2.toTuple b.2.toTuple).det) sys.Uc := by
    have heq : (fun z => (((C87.frameMatrix fun j => sys.L j z)⁻¹.map conj).submatrix c.2.toTuple b.2.toTuple).det) =
        fun z => ∑ σ : Equiv.Perm (Fin q), ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ r : Fin q, conj ((C87.frameMatrix fun j => sys.L j z)⁻¹ (c.2.toTuple (σ r)) (b.2.toTuple r)) := by
      funext z; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      (contDiffOn_prod fun r _ => Complex.conjCLE.contDiff.comp_contDiffOn (hco _ _))
  exact hdet1.mul hdet2

private lemma gc_contDiffOn_frameDerivMat {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (k : Fin (2 * n)) (a c : FormIdx n p q) :
    ContDiffOn ℝ ∞ (gc_frameDerivMat sys k a c) sys.Uc := by
  unfold gc_frameDerivMat
  refine ContDiffOn.sum fun b _ => ?_
  have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (gc_frameCoeffMat sys a b) z (coordVec n k)) sys.Uc :=
    ((gc_contDiffOn_frameCoeffMat sys a b).fderiv_of_isOpen sys.isOpen_Uc (by simp)).clm_apply
      contDiffOn_const
  exact hfd.mul (gc_contDiffOn_frameCoeffMatInv sys b c)

private lemma gc_coeffIJ_eq_sum {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (u : PQForm n p q) (a : FormIdx n p q) (z : Cn n) :
    sys.coeffIJ u a.1 a.2 z =
      ∑ b : FormIdx n p q, gc_frameCoeffMat sys a b z * PQForm.coeff u b.1 b.2 z := by
  rw [show (∑ b : FormIdx n p q, gc_frameCoeffMat sys a b z * PQForm.coeff u b.1 b.2 z) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        gc_frameCoeffMat sys a (I, J) z * PQForm.coeff u I J z from Fintype.sum_prod_type _]
  have hL : sys.coeffIJ u a.1 a.2 z =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        PQForm.coeff u I J z *
          ((C87.frameMatrix fun r => sys.L r z).submatrix I.toTuple a.1.toTuple).det *
          (((C87.frameMatrix fun r => sys.L r z).map conj).submatrix J.toTuple a.2.toTuple).det := by
    simp [C83.W9.AdmissibleSystem.coeffIJ, C87.formFrameCoeffIJ, C87.formFrameCoeff,
      C87.frameCoeff, C87.exteriorMap]
  rw [hL]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  dsimp only [gc_frameCoeffMat]
  ring

private lemma gc_pqCoeff_eq_sum {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) (u : PQForm n p q) (b : FormIdx n p q)
    {z : Cn n} (hz : z ∈ sys.Uc) :
    PQForm.coeff u b.1 b.2 z =
      ∑ c : FormIdx n p q, gc_frameCoeffMatInv sys b c z * sys.coeffIJ u c.1 c.2 z := by
  have hinv := C87.ofFrameCoeff_frameCoeff (frameMatrix_det_ne_zero sys hz) (u z)
  have hcoef : PQForm.coeff u b.1 b.2 z =
      PQForm.coeff (sys.ofCoeff (sys.formCoeff u)) b.1 b.2 z := by
    change (u z).coeff b.1 b.2 = (C87.ofFrameCoeff (fun r => sys.L r z)
      (C87.frameCoeff (fun r => sys.L r z) (u z))).coeff b.1 b.2
    rw [hinv]
  rw [hcoef, show (∑ c : FormIdx n p q, gc_frameCoeffMatInv sys b c z * sys.coeffIJ u c.1 c.2 z) =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        gc_frameCoeffMatInv sys b (I, J) z * sys.coeffIJ u I J z from Fintype.sum_prod_type _]
  have hL : PQForm.coeff (sys.ofCoeff (sys.formCoeff u)) b.1 b.2 z =
      ∑ I : MultiIdx n p, ∑ J : MultiIdx n q,
        sys.coeffIJ u I J z *
          ((C87.frameMatrix fun r => sys.L r z)⁻¹.submatrix I.toTuple b.1.toTuple).det *
          (((C87.frameMatrix fun r => sys.L r z)⁻¹.map conj).submatrix J.toTuple b.2.toTuple).det := by
    rfl
  rw [hL]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  dsimp only [gc_frameCoeffMatInv]
  ring

/-- Core identity (★): differentiating a frame coefficient along `coordVec n k` on `S.Ω ∩ sys.Uc`
yields the frame coefficient of `classicalDir S k u` plus the frame-derivative matrix term. -/
private lemma gc_coeffIJ_fderiv_coordVec {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {u : PQForm n p q} (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    (k : Fin (2 * n)) (a : FormIdx n p q) {z : Cn n} (hzΩ : z ∈ S.Ω) (hzUc : z ∈ sys.Uc) :
    fderiv ℝ (sys.coeffIJ u a.1 a.2) z (coordVec n k) =
      sys.coeffIJ (classicalDir S k u) a.1 a.2 z +
        ∑ c : FormIdx n p q, gc_frameDerivMat sys k a c z * sys.coeffIJ u c.1 c.2 z := by
  have hu_cd : ContDiffOn ℝ ∞ u S.Ω := by
    rw [contDiffOn_infty]; intro m; simpa using (hu_sm m).1
  have hu_coeff_da : ∀ b : FormIdx n p q, DifferentiableAt ℝ (PQForm.coeff u b.1 b.2) z := fun b =>
    ((((EuclideanSpace.proj (b.1, b.2) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
      hu_cd).differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hzΩ)
  have hM_da : ∀ b : FormIdx n p q, DifferentiableAt ℝ (gc_frameCoeffMat sys a b) z := fun b =>
    ((gc_contDiffOn_frameCoeffMat sys a b).differentiableOn (by simp)).differentiableAt
      (sys.isOpen_Uc.mem_nhds hzUc)
  have heq : sys.coeffIJ u a.1 a.2 =
      fun w => ∑ b : FormIdx n p q, gc_frameCoeffMat sys a b w * PQForm.coeff u b.1 b.2 w := by
    funext w; exact gc_coeffIJ_eq_sum sys u a w
  rw [heq]
  have hfd_sum : HasFDerivAt
      (fun w => ∑ b : FormIdx n p q, gc_frameCoeffMat sys a b w * PQForm.coeff u b.1 b.2 w)
      (∑ b : FormIdx n p q,
        ((fderiv ℝ (gc_frameCoeffMat sys a b) z).smulRight (PQForm.coeff u b.1 b.2 z) +
          gc_frameCoeffMat sys a b z • fderiv ℝ (PQForm.coeff u b.1 b.2) z)) z := by
    have hterm : ∀ b ∈ (Finset.univ : Finset (FormIdx n p q)),
        HasFDerivAt (fun w => gc_frameCoeffMat sys a b w * PQForm.coeff u b.1 b.2 w)
          ((fderiv ℝ (gc_frameCoeffMat sys a b) z).smulRight (PQForm.coeff u b.1 b.2 z) +
            gc_frameCoeffMat sys a b z • fderiv ℝ (PQForm.coeff u b.1 b.2) z) z := by
      intro b _
      have hmul := ((hM_da b).hasFDerivAt.mul (hu_coeff_da b).hasFDerivAt)
      convert hmul using 1
      ext v
      simp [add_comm, mul_comm]
    exact HasFDerivAt.fun_sum hterm
  rw [hfd_sum.fderiv, sum_apply]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  have h1 : (∑ b : FormIdx n p q,
      gc_frameCoeffMat sys a b z * fderiv ℝ (PQForm.coeff u b.1 b.2) z (coordVec n k)) =
      sys.coeffIJ (classicalDir S k u) a.1 a.2 z := by
    rw [gc_coeffIJ_eq_sum sys (classicalDir S k u) a z]
    refine Finset.sum_congr rfl fun b _ => ?_
    congr 1
    change fderiv ℝ (PQForm.coeff u b.1 b.2) z (coordVec n k) =
      C83.W9.fderivLim S.Ω (PQForm.coeff u b.1 b.2) z (coordVec n k)
    rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hzΩ]
  have h2 : (∑ b : FormIdx n p q,
      fderiv ℝ (gc_frameCoeffMat sys a b) z (coordVec n k) * PQForm.coeff u b.1 b.2 z) =
      ∑ c : FormIdx n p q, gc_frameDerivMat sys k a c z * sys.coeffIJ u c.1 c.2 z := by
    simp_rw [gc_pqCoeff_eq_sum sys u _ hzUc, Finset.mul_sum, gc_frameDerivMat, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h1, h2, add_comm]

/-- Forward chart-derivative formula: for a smooth form `v` vanishing outside `tsupport χ`,
its `classicalDir S k v` frame coefficients on `HalfSpaceOpen n` are expressed via `partialChart`
and zeroth-order terms of any chart lift `V` agreeing with `tildeCoeff sys v` on `{y.2 < 0}`. -/
private lemma gc_tildeCoeff_classicalDir_eq {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (_hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (_hχ_sub : tsupport χ ⊆ U)
    {χtd η₁ : C87.ChartSpace n → ℝ}
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (_hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hχtd_ts : tsupport χtd ⊆ sys.Ψ '' sys.Uc)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    {v : PQForm n p q} (hv_sm : C83.W9.SmoothOnClosureW9 S.Ω v)
    (hv_van : ∀ z ∈ S.Ω, z ∉ tsupport χ → v z = 0)
    {V : FormIdx n p q → C87.ChartSpace n → ℂ}
    (hV_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → V b y = C83.W9.tildeCoeff sys v b.1 b.2 y)
    (k : Fin (2 * n)) (a : FormIdx n p q) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    let b_coeff : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ w =>
      open Classical in if w ∈ sys.Ψ '' sys.Uc then
        ((η₁ w * C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv w) (coordVec n k))) : ℂ) else 0
    let c_coeff : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
      open Classical in if w ∈ sys.Ψ '' sys.Uc then
        -(η₁ w : ℂ) * gc_frameDerivMat sys k a b (sys.Ψinv w) else 0
    C83.W9.tildeCoeff sys (classicalDir S k v) a.1 a.2 y =
      (∑ μ : Fin (2 * n), b_coeff μ y * C87.partialChart μ (V a) y) +
        ∑ b : FormIdx n p q, c_coeff b y * V b y := by
  classical
  dsimp only
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  have hnot_ts : ∀ w ∈ sys.Ψ '' sys.Uc, w ∉ tsupport χtd → sys.Ψinv w ∉ tsupport χ := by
    intro w hwUc hnot hmem
    have hev0 : χtd =ᶠ[𝓝 w] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    obtain ⟨O, hO_sub, hO_open, hwO⟩ := mem_nhds_iff.mp hev0
    have hpre_open : IsOpen (sys.Uc ∩ sys.Ψ ⁻¹' O) :=
      sys.smooth_Ψ.continuousOn.isOpen_inter_preimage sys.isOpen_Uc hO_open
    have hz_in : sys.Ψinv w ∈ sys.Uc ∩ sys.Ψ ⁻¹' O :=
      ⟨sys.mapsTo_Ψinv hwUc, by simp [sys.right_inv hwUc, hwO]⟩
    have hχ_ev0 : χ =ᶠ[𝓝 (sys.Ψinv w)] 0 := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨sys.Uc ∩ sys.Ψ ⁻¹' O,
        hpre_open.mem_nhds hz_in, fun z hz => ?_⟩
      have hψz : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hz.1, rfl⟩
      have h0 : χtd (sys.Ψ z) = 0 := hO_sub hz.2
      rw [hχtd_in (sys.Ψ z) hψz, sys.left_inv z hz.1] at h0
      exact h0
    exact (notMem_tsupport_iff_eventuallyEq.mpr hχ_ev0) hmem
  by_cases hyts : y ∈ tsupport χtd
  · have hyUc : y ∈ sys.Ψ '' sys.Uc := hχtd_ts hyts
    have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
    have hzΩ : sys.Ψinv y ∈ S.Ω :=
      (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc)).mpr (by rw [sys.r_Ψinv hyUc]; exact hy)
    have hη1 : η₁ y = 1 := hη₁_ts y hyts
    have hv_cd : ContDiffOn ℝ ∞ v S.Ω := by
      rw [contDiffOn_infty]; intro m; simpa using (hv_sm m).1
    have hcoeff_da : DifferentiableAt ℝ (sys.coeffIJ v a.1 a.2) (sys.Ψinv y) := by
      have heq : sys.coeffIJ v a.1 a.2 =
          fun w => ∑ b : FormIdx n p q, gc_frameCoeffMat sys a b w * PQForm.coeff v b.1 b.2 w := by
        funext w; exact gc_coeffIJ_eq_sum sys v a w
      rw [heq]
      refine DifferentiableAt.fun_sum fun b _ => ?_
      have hM := ((gc_contDiffOn_frameCoeffMat sys a b).differentiableOn (by simp)).differentiableAt
        (sys.isOpen_Uc.mem_nhds hzUc)
      have hv_b := ((((EuclideanSpace.proj (b.1, b.2) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
        hv_cd).differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hzΩ)
      exact hM.mul hv_b
    have hΨinv_da : DifferentiableAt ℝ sys.Ψinv y :=
      (sys.smooth_Ψinv.differentiableOn (by simp)).differentiableAt (sys.isOpen_image.mem_nhds hyUc)
    have hΨ_da : DifferentiableAt ℝ sys.Ψ (sys.Ψinv y) :=
      (sys.smooth_Ψ.differentiableOn (by simp)).differentiableAt (sys.isOpen_Uc.mem_nhds hzUc)
    have hVa_ev : V a =ᶠ[𝓝 y] (sys.coeffIJ v a.1 a.2 ∘ sys.Ψinv) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨sys.Ψ '' sys.Uc ∩ {w : C87.ChartSpace n | w.2 < 0},
          (sys.isOpen_image.inter hH_open).mem_nhds ⟨hyUc, hy⟩, fun w hw => ?_⟩
      have hwlt : w.2 < 0 := hw.2
      rw [hV_eq a w hwlt]
      simp [C83.W9.tildeCoeff, hw.1, hwlt.le]
    have hVa_da : DifferentiableAt ℝ (V a) y :=
      (hcoeff_da.comp y hΨinv_da).congr_of_eventuallyEq hVa_ev
    have hcomp_ev : (V a ∘ sys.Ψ) =ᶠ[𝓝 (sys.Ψinv y)] sys.coeffIJ v a.1 a.2 := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨S.Ω ∩ sys.Uc, (S.isOpen_Ω.inter sys.isOpen_Uc).mem_nhds ⟨hzΩ, hzUc⟩, fun z hz => ?_⟩
      have hψz_lt : (sys.Ψ z).2 < 0 := by
        rw [sys.last_eq_r z hz.2]
        exact (S.isDefining_r.mem_iff z (sys.Uc_sub_Vr hz.2)).mp hz.1
      have hψz_Uc : sys.Ψ z ∈ sys.Ψ '' sys.Uc := ⟨z, hz.2, rfl⟩
      change V a (sys.Ψ z) = _
      rw [hV_eq a (sys.Ψ z) hψz_lt]
      simp [C83.W9.tildeCoeff, hψz_Uc, hψz_lt.le, sys.left_inv z hz.2]
    have hchain : fderiv ℝ (sys.coeffIJ v a.1 a.2) (sys.Ψinv y) (coordVec n k) =
        ∑ μ : Fin (2 * n),
          (C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv y) (coordVec n k)) : ℂ) *
            C87.partialChart μ (V a) y := by
      rw [← hcomp_ev.fderiv_eq]
      have hVa_da' : HasFDerivAt (V a) (fderiv ℝ (V a) y) (sys.Ψ (sys.Ψinv y)) := by
        rw [sys.right_inv hyUc]; exact hVa_da.hasFDerivAt
      have hcomp_fd' : fderiv ℝ (V a ∘ sys.Ψ) (sys.Ψinv y) =
          (fderiv ℝ (V a) y).comp (fderiv ℝ sys.Ψ (sys.Ψinv y)) :=
        (hVa_da'.comp (sys.Ψinv y) hΨ_da.hasFDerivAt).fderiv
      rw [hcomp_fd', ContinuousLinearMap.comp_apply]
      conv_lhs => rw [gc_chart_basis_decomp S.hn (fderiv ℝ sys.Ψ (sys.Ψinv y) (coordVec n k))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [map_smul, Complex.real_smul]
      rfl
    have hstar := gc_coeffIJ_fderiv_coordVec sys hv_sm k a hzΩ hzUc
    have hLHS : C83.W9.tildeCoeff sys (classicalDir S k v) a.1 a.2 y =
        sys.coeffIJ (classicalDir S k v) a.1 a.2 (sys.Ψinv y) := by
      simp [C83.W9.tildeCoeff, hyUc, hy.le]
    have hVb : ∀ b, V b y = sys.coeffIJ v b.1 b.2 (sys.Ψinv y) := fun b => by
      rw [hV_eq b y hy]; simp [C83.W9.tildeCoeff, hyUc, hy.le]
    rw [hLHS]
    simp only [hyUc, ↓reduceIte, hη1, one_mul, Complex.ofReal_one, neg_mul, hVb]
    rw [Finset.sum_neg_distrib, ← hchain, hstar]
    ring
  · -- Outside `tsupport χtd`, both sides vanish identically.
    have hV_ev0 : ∀ b : FormIdx n p q, V b =ᶠ[𝓝 y] 0 := by
      intro b
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport χtd)ᶜ ∩ {w : C87.ChartSpace n | w.2 < 0},
          ((isClosed_tsupport χtd).isOpen_compl.inter hH_open).mem_nhds ⟨hyts, hy⟩, fun w hw => ?_⟩
      have hwlt : w.2 < 0 := hw.2
      rw [hV_eq b w hwlt]
      by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
      · have hzUc := sys.mapsTo_Ψinv hwUc
        have hzΩ : sys.Ψinv w ∈ S.Ω :=
          (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc)).mpr (by rw [sys.r_Ψinv hwUc]; exact hwlt)
        have hz_not : sys.Ψinv w ∉ tsupport χ := hnot_ts w hwUc hw.1
        simp only [C83.W9.tildeCoeff, hwUc, hwlt.le, and_self, ↓reduceIte, Pi.zero_apply]
        exact coeffIJ_zero_at sys v b.1 b.2 (hv_van (sys.Ψinv w) hzΩ hz_not)
      · simp [C83.W9.tildeCoeff, hwUc]
    have hRHS0 : (∑ μ : Fin (2 * n), (if y ∈ sys.Ψ '' sys.Uc then
          ((η₁ y * C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv y) (coordVec n k))) : ℂ) else 0) *
            C87.partialChart μ (V a) y) +
        ∑ b : FormIdx n p q, (if y ∈ sys.Ψ '' sys.Uc then
          -(η₁ y : ℂ) * gc_frameDerivMat sys k a b (sys.Ψinv y) else 0) * V b y = 0 := by
      have h1 : ∀ μ, C87.partialChart μ (V a) y = 0 := fun μ => by
        simp [C87.partialChart, (hV_ev0 a).fderiv_eq]
      have h2 : ∀ b, V b y = 0 := fun b => (hV_ev0 b).self_of_nhds
      simp [h1, h2]
    rw [hRHS0]
    by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
    · have hzUc := sys.mapsTo_Ψinv hyUc
      have hzΩ : sys.Ψinv y ∈ S.Ω :=
        (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc)).mpr (by rw [sys.r_Ψinv hyUc]; exact hy)
      have hz_not : sys.Ψinv y ∉ tsupport χ := hnot_ts y hyUc hyts
      have hv_ev0 : ∀ I J, PQForm.coeff v I J =ᶠ[𝓝 (sys.Ψinv y)] 0 := fun I J =>
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨S.Ω ∩ (tsupport χ)ᶜ,
          (S.isOpen_Ω.inter (isClosed_tsupport χ).isOpen_compl).mem_nhds ⟨hzΩ, hz_not⟩,
          fun z hz => by simp [PQForm.coeff, hv_van z hz.1 hz.2]⟩
      have hdv0 : classicalDir S k v (sys.Ψinv y) = 0 := by
        apply FormFiber.ext; intro I J
        change C83.W9.fderivLim S.Ω (PQForm.coeff v I J) (sys.Ψinv y) (coordVec n k) = 0
        rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hzΩ, (hv_ev0 I J).fderiv_eq]
        simp
      simp only [C83.W9.tildeCoeff, hyUc, hy.le, and_self, ↓reduceIte]
      exact coeffIJ_zero_at sys (classicalDir S k v) a.1 a.2 hdv0
    · simp [C83.W9.tildeCoeff, hyUc]

/-- Inverse chart-derivative formula: on `{y.2 < 0}`, `χtd * partialChart μ (G_W a)` is a smooth
linear combination of `F_{j,a}` (frame coefficients of `χ₁ • classicalDir S j u`) and `G_W c`. -/
private lemma gc_chi_mul_partialChart_eq {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (_hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ} (_hχ_sub : tsupport χ ⊆ U) (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {χtd η₁ : C87.ChartSpace n → ℝ}
    (hχtd_cd : ContDiff ℝ ∞ χtd)
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    {u : PQForm n p q} (hu_sm : C83.W9.SmoothOnClosureW9 S.Ω u)
    {G_W : FormIdx n p q → C87.ChartSpace n → ℂ}
    (hGW_eq : ∀ c (y : C87.ChartSpace n), y.2 ≤ 0 →
      G_W c y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) c.1 c.2 y)
    {F : Fin (2 * n) → FormIdx n p q → C87.ChartSpace n → ℂ}
    (hF_eq : ∀ j c (y : C87.ChartSpace n), y.2 ≤ 0 →
      F j c y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • classicalDir S j u z) c.1 c.2 y)
    (μ : Fin (2 * n)) (a : FormIdx n p q) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    let d_coeff : Fin (2 * n) → C87.ChartSpace n → ℂ := fun j w =>
      open Classical in if w ∈ sys.Ψ '' sys.Uc then
        ((η₁ w * (W9KohnNirenberg.cnRealEquiv n
          (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j) : ℂ) else 0
    let e_coeff : FormIdx n p q → C87.ChartSpace n → ℂ := fun c w =>
      open Classical in if w ∈ sys.Ψ '' sys.Uc then
        (η₁ w : ℂ) * ∑ j : Fin (2 * n),
          ((W9KohnNirenberg.cnRealEquiv n
            (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j : ℂ) *
            gc_frameDerivMat sys j a c (sys.Ψinv w) else 0
    (χtd y : ℂ) * C87.partialChart μ (G_W a) y =
      (∑ j : Fin (2 * n), ((χtd y : ℂ) * d_coeff j y) * F j a y) +
        ∑ c : FormIdx n p q, ((χtd y : ℂ) * e_coeff c y) * G_W c y := by
  classical
  dsimp only
  by_cases hχ0 : χtd y = 0
  · simp [hχ0]
  · have hyUc : y ∈ sys.Ψ '' sys.Uc := by
      by_contra hnot; exact hχ0 (hχtd_out y hnot)
    have hyts : y ∈ tsupport χtd := subset_tsupport _ hχ0
    have hη1 : η₁ y = 1 := hη₁_ts y hyts
    have hzUc : sys.Ψinv y ∈ sys.Uc := sys.mapsTo_Ψinv hyUc
    have hzΩ : sys.Ψinv y ∈ S.Ω :=
      (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc)).mpr (by rw [sys.r_Ψinv hyUc]; exact hy)
    have hχ1_at : ∀ w : C87.ChartSpace n, χtd w ≠ 0 →
        w ∈ sys.Ψ '' sys.Uc ∧ χ₁ (sys.Ψinv w) = 1 := by
      intro w hw
      have hwUc : w ∈ sys.Ψ '' sys.Uc := by by_contra hnot; exact hw (hχtd_out w hnot)
      have hχw : χ (sys.Ψinv w) ≠ 0 := by rwa [← hχtd_in w hwUc]
      exact ⟨hwUc, hχ_eq (sys.Ψinv w) (subset_tsupport _ hχw)⟩
    have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
    have hsupp_open : IsOpen {w : C87.ChartSpace n | χtd w ≠ 0} :=
      isOpen_ne_fun hχtd_cd.continuous continuous_const
    have hGW_ev : G_W a =ᶠ[𝓝 y] (sys.coeffIJ u a.1 a.2 ∘ sys.Ψinv) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨{w : C87.ChartSpace n | χtd w ≠ 0} ∩ {w : C87.ChartSpace n | w.2 < 0},
          (hsupp_open.inter hH_open).mem_nhds ⟨hχ0, hy⟩, fun w hw => ?_⟩
      have hwlt : w.2 < 0 := hw.2
      obtain ⟨hwUc, hχ1w⟩ := hχ1_at w hw.1
      rw [hGW_eq a w hwlt.le]
      simp only [C83.W9.tildeCoeff, hwUc, hwlt.le, and_self, ↓reduceIte, Function.comp_apply]
      refine coeffIJ_congr_at sys a.1 a.2 ?_
      simp [hχ1w]
    have hu_cd : ContDiffOn ℝ ∞ u S.Ω := by
      rw [contDiffOn_infty]; intro m; simpa using (hu_sm m).1
    have hcoeff_da : DifferentiableAt ℝ (sys.coeffIJ u a.1 a.2) (sys.Ψinv y) := by
      have heq : sys.coeffIJ u a.1 a.2 =
          fun w => ∑ b : FormIdx n p q, gc_frameCoeffMat sys a b w * PQForm.coeff u b.1 b.2 w := by
        funext w; exact gc_coeffIJ_eq_sum sys u a w
      rw [heq]
      refine DifferentiableAt.fun_sum fun b _ => ?_
      have hM := ((gc_contDiffOn_frameCoeffMat sys a b).differentiableOn (by simp)).differentiableAt
        (sys.isOpen_Uc.mem_nhds hzUc)
      have hu_b := ((((EuclideanSpace.proj (b.1, b.2) : FormFiber n p q →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn
        hu_cd).differentiableOn (by simp)).differentiableAt (S.isOpen_Ω.mem_nhds hzΩ)
      exact hM.mul hu_b
    have hΨinv_da : DifferentiableAt ℝ sys.Ψinv y :=
      (sys.smooth_Ψinv.differentiableOn (by simp)).differentiableAt (sys.isOpen_image.mem_nhds hyUc)
    have hpc : C87.partialChart μ (G_W a) y =
        ∑ j : Fin (2 * n),
          ((W9KohnNirenberg.cnRealEquiv n (fderiv ℝ sys.Ψinv y (C87.chartBasisVec n μ))).ofLp j : ℂ) *
            fderiv ℝ (sys.coeffIJ u a.1 a.2) (sys.Ψinv y) (coordVec n j) := by
      change fderiv ℝ (G_W a) y (C87.chartBasisVec n μ) = _
      rw [hGW_ev.fderiv_eq, (hcoeff_da.hasFDerivAt.comp y hΨinv_da.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply]
      conv_lhs => rw [gc_cn_basis_decomp (fderiv ℝ sys.Ψinv y (C87.chartBasisVec n μ))]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, Complex.real_smul]
    have hχ1y := (hχ1_at y hχ0).2
    have hFy : ∀ j, F j a y = sys.coeffIJ (classicalDir S j u) a.1 a.2 (sys.Ψinv y) := fun j => by
      rw [hF_eq j a y hy.le]
      simp only [C83.W9.tildeCoeff, hyUc, hy.le, and_self, ↓reduceIte]
      exact coeffIJ_congr_at sys a.1 a.2 (by simp [hχ1y])
    have hGWy : ∀ c, G_W c y = sys.coeffIJ u c.1 c.2 (sys.Ψinv y) := fun c => by
      rw [hGW_eq c y hy.le]
      simp only [C83.W9.tildeCoeff, hyUc, hy.le, and_self, ↓reduceIte]
      exact coeffIJ_congr_at sys c.1 c.2 (by simp [hχ1y])
    rw [hpc]
    simp_rw [gc_coeffIJ_fderiv_coordVec sys hu_sm _ a hzΩ hzUc, mul_add, Finset.sum_add_distrib]
    simp only [hyUc, ↓reduceIte, hη1, one_mul, Complex.ofReal_one, hFy, hGWy]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => by ring
    · simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => by ring

/-- Smooth compactly supported lift of `ψ * tanBesselL2 r δ m g` agreeing on `{y.2 < 0}`. -/
private lemma gc_mul_tanBesselL2_schwartz_lift {n : ℕ} (r δ : ℝ) (m : ℕ) (hδ : 0 < δ)
    (hm : r ≤ (2 * m : ℝ))
    {ψ g : C87.ChartSpace n → ℂ} (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hg_cd : ContDiff ℝ ∞ g) (hg_cs : HasCompactSupport g) :
    ∃ H : C87.ChartSpace n → ℂ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      (∀ y : C87.ChartSpace n, y.2 < 0 → H y = ψ y * TangentialBesselOp.tanBesselL2 r δ m g y) := by
  let F₀ := TangentialMultiplier.ccInfToSchwartz hg_cd hg_cs
  let sym := TangentialBesselOp.tanRegSymbol (d := 2 * n - 1) r δ m
  let M := TangentialMultiplier.tangentialMultCLM sym F₀
  refine ⟨fun y => ψ y * M y, hψ_cd.mul (M.smooth ⊤), hψ_cs.mul_right, fun y hy => ?_⟩
  have hsp := (tanBesselL2_slice_props (sliceCCInf_of_contDiff_hasCompactSupport hg_cd hg_cs)
    hδ m hm y.2 hy).2.2.1 y.1
  simp only [Prod.mk.eta] at hsp
  have hslice : (fun z' => g (z', y.2)) = fun z' => F₀ (z', y.2) := funext fun _ => rfl
  have hM : M y = TangentialBesselOp.tanBesselL2 r δ m g y := by
    rw [hsp, hslice, ← tangentialMultFn_eq_fourierInvHat sym F₀ y,
      ← TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn
        (TangentialBesselOp.hasTemperateGrowth_tanRegSymbol r hδ.le m) F₀ y]
  dsimp only
  rw [hM]

/-- Type II (zero-order) pairing bound: covers all cutoff/density/frame zeroth-order terms in
`[∂_k, T*]` uniformly in `δ > 0`. -/
private lemma gc_pairing_zeroOrder_T_tan_le {n : ℕ} (r_prev r ε : ℝ) (m : ℕ)
    (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (_hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (χtd : C87.ChartSpace n → ℝ) (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (ψ ϕ : C87.ChartSpace n → ℂ)
    (hψ_cd : ContDiff ℝ ∞ ψ) (hψ_cs : HasCompactSupport ψ)
    (hϕ_cd : ContDiff ℝ ∞ ϕ) (_hϕ_cs : HasCompactSupport ϕ) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ {F G_Φ G_W : C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ContDiff ℝ ∞ G_Φ → HasCompactSupport G_Φ →
        ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
        (∀ y : C87.ChartSpace n, y.2 < 0 → G_Φ y = T_tan r δ m χtd G_W y) →
        |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
            (ψ y * T_tan r δ m χtd (fun w => ϕ w * G_Φ w) y) ∂volume).re| ≤
          C₁ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
            C₂ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) := by
  have hm : r ≤ (2 * m : ℝ) := by linarith
  have htot_le : r + (r - r_prev) ≤ (2 * m : ℝ) := by linarith
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  let ψ' : C87.ChartSpace n → ℂ := fun y => ψ y * (χtd y : ℂ)
  let ϕ' : C87.ChartSpace n → ℂ := fun w => ((χtd w : ℂ) * ϕ w) * (χtd w : ℂ)
  obtain ⟨Cr, hCr0, hCr⟩ := toReal_inner_halfSpace_ratio_mul_tanBessel r_prev r r m hrp_le hm hm
    htot_le ψ' ϕ' (hψ_cd.mul hχC_cd) hψ_cs.mul_right
    ((hχC_cd.mul hϕ_cd).mul hχC_cd) hχC_cs.mul_right.mul_right
  obtain ⟨Cχ, hCχ0, hCχ⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs
    (r + (r - r_prev)) m htot_le
  refine ⟨1, (4 : ℝ)⁻¹ * Cr * Cχ, by positivity, by positivity,
    fun {δ} hδ {F} {G_Φ} {G_W} hF hF_mem hGΦ_cd hGΦ_cs hGW_cd hGW_cs hGΦ_eq => ?_⟩
  have hGW_sl := sliceCCInf_of_contDiff_hasCompactSupport hGW_cd hGW_cs
  have hGW_mem : MemLp G_W 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hGW_cd.continuous.memLp_of_hasCompactSupport hGW_cs : MemLp _ 2 volume).restrict _
  have hχGW_sl := sliceCCInf_mul_contDiff hχC_cd hGW_sl
  have hχGW_mem : MemLp (fun z => (χtd z : ℂ) * G_W z) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := memLp_mul_bounded hχC_cd hχC_cs hGW_mem
  have hG_cd : ContDiff ℝ ∞ (fun w => (χtd w : ℂ) * (ϕ w * G_Φ w)) :=
    hχC_cd.mul (hϕ_cd.mul hGΦ_cd)
  have hG_cs : HasCompactSupport (fun w => (χtd w : ℂ) * (ϕ w * G_Φ w)) :=
    hχC_cs.mul_right
  have hG_sl := sliceCCInf_of_contDiff_hasCompactSupport hG_cd hG_cs
  have hG_mem : MemLp (fun w => (χtd w : ℂ) * (ϕ w * G_Φ w)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hG_cd.continuous.memLp_of_hasCompactSupport hG_cs : MemLp _ 2 volume).restrict _
  have hcongr : (∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
        (ψ y * T_tan r δ m χtd (fun w => ϕ w * G_Φ w) y) ∂volume) =
      ∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
        (ψ' y * TangentialBesselOp.tanBesselL2 r δ m (fun w => (χtd w : ℂ) * (ϕ w * G_Φ w)) y)
        ∂volume := by
    refine setIntegral_congr_fun (measurableSet_halfSpaceOpen n) fun y _ => ?_
    dsimp only [T_tan, ψ']
    ring
  rw [hcongr]
  have hb := hCr hδ (τ := 1) zero_lt_one hF hF_mem hG_sl hG_mem hχGW_sl hχGW_mem fun w hw => by
    rw [hGΦ_eq w hw]; dsimp only [T_tan, ϕ']; ring
  have hχ_bnd : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m
        (fun z => (χtd z : ℂ) * G_W z)) ≤
      Cχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) :=
    (hCχ hδ hGW_sl hGW_mem).trans (mul_le_mul_of_nonneg_left
      (toReal_tanBesselL2_halfSpace_mono_le (by linarith) m hre_le hδ hGW_sl hGW_mem) hCχ0)
  have hmul : (4 * 1)⁻¹ * Cr * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m
        (fun z => (χtd z : ℂ) * G_W z)) ≤
      (4 : ℝ)⁻¹ * Cr * Cχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) := by
    calc (4 * 1 : ℝ)⁻¹ * Cr * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m
          (fun z => (χtd z : ℂ) * G_W z))
        = ((4 : ℝ)⁻¹ * Cr) * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - r_prev)) δ m
          (fun z => (χtd z : ℂ) * G_W z)) := by ring
      _ ≤ ((4 : ℝ)⁻¹ * Cr) * (Cχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W)) :=
          mul_le_mul_of_nonneg_left hχ_bnd (mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 4)) hCr0)
      _ = (4 : ℝ)⁻¹ * Cr * Cχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W) := by ring
  linarith

/-- Type III (commutator `[b, T_tan]` on `∂_{y_μ} G_tot`) pairing bound, uniformly in `δ > 0`.
Uses `toReal_inner_halfSpace_ratio_comm_tanBessel` for all `μ : Fin (2 * n)` (both tangential
and normal!) since `2r - 1 - r_prev ≤ r_prev` when `r ≤ r_prev + ε/2` and `ε ≤ 1`. -/
private lemma gc_pairing_comm_partialChart_Gtot_le {n p q : ℕ} (r_prev r ε : ℝ) (m : ℕ)
    (hrp_le : r_prev ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (_hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (χtd κtd_fn : C87.ChartSpace n → ℝ)
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (μ : Fin (2 * n)) (b_mult : C87.ChartSpace n → ℂ)
    (hb_cd : ContDiff ℝ ∞ b_mult) (hb_cs : HasCompactSupport b_mult)
    (d_coeff : Fin (2 * n) → C87.ChartSpace n → ℂ)
    (hd_cd : ∀ j, ContDiff ℝ ∞ (d_coeff j)) (_hd_cs : ∀ j, HasCompactSupport (d_coeff j))
    (e_coeff : FormIdx n p q → C87.ChartSpace n → ℂ)
    (he_cd : ∀ c, ContDiff ℝ ∞ (e_coeff c)) (_he_cs : ∀ c, HasCompactSupport (e_coeff c)) :
    ∃ C₁ C₂ C₃ C₄ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧ ∀ {δ : ℝ}, 0 < δ →
      ∀ {F_cur G_tot G_W_a : C87.ChartSpace n → ℂ}
        {F_all : Fin (2 * n) → C87.ChartSpace n → ℂ}
        {G_W_all : FormIdx n p q → C87.ChartSpace n → ℂ},
        SliceCCInfOnHalfSpace F_cur → MemLp F_cur 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
        ContDiff ℝ ∞ G_tot → HasCompactSupport G_tot →
        ContDiff ℝ ∞ G_W_a → HasCompactSupport G_W_a →
        (∀ j, SliceCCInfOnHalfSpace (F_all j) ∧
          MemLp (F_all j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
        (∀ c, SliceCCInfOnHalfSpace (G_W_all c) ∧
          MemLp (G_W_all c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
        (∀ y : C87.ChartSpace n, y.2 < 0 →
          G_tot y = ((κtd_fn y : ℂ) * (χtd y : ℂ)) *
            TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W_a z) y) →
        (∀ y : C87.ChartSpace n, y.2 < 0 →
          (χtd y : ℂ) * C87.partialChart μ G_W_a y =
            (∑ j : Fin (2 * n), ((χtd y : ℂ) * d_coeff j y) * F_all j y) +
              ∑ c : FormIdx n p q, ((χtd y : ℂ) * e_coeff c y) * G_W_all c y) →
        |(∫ y in C83.W9.HalfSpaceOpen n, F_cur y * starRingEnd ℂ
            (b_mult y * T_tan r δ m χtd (C87.partialChart μ G_tot) y -
              T_tan r δ m χtd (fun w => b_mult w * C87.partialChart μ G_tot w) y) ∂volume).re| ≤
          C₁ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_cur) +
            C₂ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) +
            C₃ * ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) +
            C₄ * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)) := by
  classical
  have hm : r ≤ (2 * m : ℝ) := by linarith
  have hcomm_le_rp : r + (r - 1 - r_prev) ≤ r_prev := by linarith
  have hcomm_le_2m : r + (r - 1 - r_prev) ≤ (2 * m : ℝ) := by linarith
  have hrp_le_re : r_prev ≤ r_prev + ε := by linarith
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  let ϕ₀ : C87.ChartSpace n → ℂ := fun w => (κtd_fn w : ℂ) * (χtd w : ℂ)
  have hϕ₀_cd : ContDiff ℝ ∞ ϕ₀ := hκC_cd.mul hχC_cd
  have hϕ₀_cs : HasCompactSupport ϕ₀ := hκC_cs.mul_right
  let dϕ₀ : C87.ChartSpace n → ℂ := C87.partialChart μ ϕ₀
  have hdϕ₀_cd : ContDiff ℝ ∞ dϕ₀ := (hϕ₀_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdϕ₀_cs : HasCompactSupport dϕ₀ :=
    HasCompactSupport.of_support_subset_isCompact hϕ₀_cs.isCompact fun w hw => by
      by_contra hnot
      exact hw (by simp [dϕ₀, C87.partialChart, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])
  let dχ : C87.ChartSpace n → ℂ := C87.partialChart μ (fun z => (χtd z : ℂ))
  have hdχ_cd : ContDiff ℝ ∞ dχ := (hχC_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdχ_cs : HasCompactSupport dχ :=
    HasCompactSupport.of_support_subset_isCompact hχC_cs.isCompact fun w hw => by
      by_contra hnot
      exact hw (by simp [dχ, C87.partialChart, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])
  let ψ₁ : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * dϕ₀ w
  let ψ₂ : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * ϕ₀ w
  have hψ₁_cd : ContDiff ℝ ∞ ψ₁ := hχC_cd.mul hdϕ₀_cd
  have hψ₁_cs : HasCompactSupport ψ₁ := hχC_cs.mul_right
  have hψ₂_cd : ContDiff ℝ ∞ ψ₂ := hχC_cd.mul hϕ₀_cd
  have hψ₂_cs : HasCompactSupport ψ₂ := hχC_cs.mul_right
  -- Uniform-in-δ constants.
  obtain ⟨CχF, hCχF0, hCχF⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs r_prev m hrp_le
  obtain ⟨Cm1, hCm10, hCm1⟩ := toReal_inner_halfSpace_ratio_comm_tanBessel r_prev r r m hrp_le hm hm
    hcomm_le_2m b_mult ψ₁ hb_cd hb_cs hψ₁_cd hψ₁_cs
  obtain ⟨Cm2, hCm20, hCm2⟩ := toReal_inner_halfSpace_ratio_comm_tanBessel r_prev r r m hrp_le hm hm
    hcomm_le_2m b_mult ψ₂ hb_cd hb_cs hψ₂_cd hψ₂_cs
  obtain ⟨CχW, hCχW0, hCχW⟩ := toReal_tanBesselL2_halfSpace_mul_le hχC_cd hχC_cs r_prev m hrp_le
  obtain ⟨Cdχ, hCdχ0, hCdχ⟩ := toReal_tanBesselL2_halfSpace_mul_le hdχ_cd hdχ_cs r_prev m hrp_le
  have hCd_ex := fun j : Fin (2 * n) =>
    toReal_tanBesselL2_halfSpace_mul_le (hχC_cd.mul (hd_cd j)) hχC_cs.mul_right r_prev m hrp_le
  let Cd : Fin (2 * n) → ℝ := fun j => (hCd_ex j).choose
  have hCd0 : ∀ j, 0 ≤ Cd j := fun j => (hCd_ex j).choose_spec.1
  have hCd : ∀ j {δ}, 0 < δ → ∀ {f}, SliceCCInfOnHalfSpace f →
      MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (fun z => ((χtd z : ℂ) * d_coeff j z) * f z)) ≤
        Cd j * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m f) :=
    fun j => (hCd_ex j).choose_spec.2
  have hCe_ex := fun c : FormIdx n p q =>
    toReal_tanBesselL2_halfSpace_mul_le (hχC_cd.mul (he_cd c)) hχC_cs.mul_right r_prev m hrp_le
  let Ce : FormIdx n p q → ℝ := fun c => (hCe_ex c).choose
  have hCe0 : ∀ c, 0 ≤ Ce c := fun c => (hCe_ex c).choose_spec.1
  have hCe : ∀ c {δ}, 0 < δ → ∀ {f}, SliceCCInfOnHalfSpace f →
      MemLp f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (fun z => ((χtd z : ℂ) * e_coeff c z) * f z)) ≤
        Ce c * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m f) :=
    fun c => (hCe_ex c).choose_spec.2
  let M_d : ℝ := ∑ j : Fin (2 * n), Cd j
  let M_e : ℝ := ∑ c : FormIdx n p q, Ce c
  have hMd0 : 0 ≤ M_d := Finset.sum_nonneg fun j _ => hCd0 j
  have hMe0 : 0 ≤ M_e := Finset.sum_nonneg fun c _ => hCe0 c
  let K_d : ℝ := ((Fintype.card (Fin (2 * n)) : ℝ) + 1) * M_d
  let K_e : ℝ := ((Fintype.card (FormIdx n p q) : ℝ) + 1) * M_e
  let C₁ : ℝ := 2 * CχF
  let C₂ : ℝ := (4 : ℝ)⁻¹ * Cm1 * CχW + (4 : ℝ)⁻¹ * Cm2 * (4 * Cdχ)
  let C₃ : ℝ := (4 : ℝ)⁻¹ * Cm2 * (4 * K_d)
  let C₄ : ℝ := (4 : ℝ)⁻¹ * Cm2 * (4 * K_e)
  refine ⟨C₁, C₂, C₃, C₄, by positivity, by positivity, by positivity, by positivity,
    fun {δ} hδ {F_cur} {G_tot} {G_W_a} {F_all} {G_W_all} hF_sl hF_mem hGt_cd hGt_cs hGWa_cd hGWa_cs
      hFall hGWall hGt_eq hχ_dGW => ?_⟩
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  let G_f : C87.ChartSpace n → ℂ := fun z => (χtd z : ℂ) * G_W_a z
  have hGf_cd : ContDiff ℝ ∞ G_f := hχC_cd.mul hGWa_cd
  have hGf_cs : HasCompactSupport G_f := hχC_cs.mul_right
  have hGf_sl := sliceCCInf_of_contDiff_hasCompactSupport hGf_cd hGf_cs
  have hGf_mem : MemLp G_f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hGf_cd.continuous.memLp_of_hasCompactSupport hGf_cs : MemLp _ 2 volume).restrict _
  have hGWa_sl := sliceCCInf_of_contDiff_hasCompactSupport hGWa_cd hGWa_cs
  have hGWa_mem : MemLp G_W_a 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hGWa_cd.continuous.memLp_of_hasCompactSupport hGWa_cs : MemLp _ 2 volume).restrict _
  let dG_f : C87.ChartSpace n → ℂ := C87.partialChart μ G_f
  have hdGf_cd : ContDiff ℝ ∞ dG_f := (hGf_cd.fderiv_right (by simp)).clm_apply contDiff_const
  have hdGf_cs : HasCompactSupport dG_f :=
    HasCompactSupport.of_support_subset_isCompact hGf_cs.isCompact fun w hw => by
      by_contra hnot
      exact hw (by simp [dG_f, C87.partialChart, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])
  have hdGf_sl := sliceCCInf_of_contDiff_hasCompactSupport hdGf_cd hdGf_cs
  have hdGf_mem : MemLp dG_f 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hdGf_cd.continuous.memLp_of_hasCompactSupport hdGf_cs : MemLp _ 2 volume).restrict _
  -- Step 1: Leibniz + commute `partialChart μ` with `tanBesselL2` on `G_tot = ϕ₀ * Λ^r_δ G_f`.
  have hdGt_eq : ∀ w : C87.ChartSpace n, w.2 < 0 →
      C87.partialChart μ G_tot w =
        dϕ₀ w * TangentialBesselOp.tanBesselL2 r δ m G_f w +
          ϕ₀ w * TangentialBesselOp.tanBesselL2 r δ m dG_f w := by
    intro w hw
    have hev : G_tot =ᶠ[𝓝 w] fun z => ϕ₀ z * TangentialBesselOp.tanBesselL2 r δ m G_f z :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hw, hGt_eq⟩
    have hL_da : DifferentiableAt ℝ (TangentialBesselOp.tanBesselL2 r δ m G_f) w := by
      let g := hGf_cs.toSchwartzMap hGf_cd
      have hev_m : TangentialBesselOp.tanBesselL2 r δ m G_f =ᶠ[𝓝 w]
          TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g := by
        refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hw, fun z hz => ?_⟩
        obtain ⟨_, _, hT_eq', _, _⟩ := tanBesselL2_slice_props hGf_sl hδ m hm z.2 hz
        have h1 := hT_eq' z.1; simp only [Prod.mk.eta] at h1
        rw [h1, tangentialMultFn_eq_fourierInvHat]; rfl
      have hm_tg := TangentialBesselOp.hasTemperateGrowth_tanRegSymbol (d := 2 * n - 1) r hδ.le m
      have hsch : TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g =
          (TangentialMultiplier.tangentialMultCLM (TangentialBesselOp.tanRegSymbol r δ m) g :
            C87.ChartSpace n → ℂ) :=
        funext fun z => (TangentialMultiplier.tangentialMultCLM_apply_eq_tangentialMultFn hm_tg g z).symm
      have hdiff : DifferentiableAt ℝ
          (TangentialMultiplier.tangentialMultFn (TangentialBesselOp.tanRegSymbol r δ m) g) w := by
        rw [hsch]
        exact ((TangentialMultiplier.tangentialMultCLM (TangentialBesselOp.tanRegSymbol r δ m) g).smooth ⊤
          |>.differentiable (by simp)) w
      exact hdiff.congr_of_eventuallyEq hev_m
    have hderiv : C87.partialChart μ G_tot w =
        dϕ₀ w * TangentialBesselOp.tanBesselL2 r δ m G_f w +
          ϕ₀ w * C87.partialChart μ (TangentialBesselOp.tanBesselL2 r δ m G_f) w := by
      change fderiv ℝ G_tot w (C87.chartBasisVec n μ) = _
      rw [hev.fderiv_eq]
      exact partialChart_mul_leibniz μ ((hϕ₀_cd.differentiable (by simp)) w) hL_da
    rw [hderiv, partialChart_tanBesselL2_of_schwartz_eqOn r hδ m hm hGf_cd hGf_cs (fun _ _ => rfl) μ hw]
  -- Step 2: `C_c^∞` lifts `H₁, H₂` for the two summands of `χtd * partialChart μ G_tot`.
  obtain ⟨H₁, hH₁_cd, hH₁_cs, hH₁_eq⟩ := gc_mul_tanBesselL2_schwartz_lift r δ m hδ hm
    hψ₁_cd hψ₁_cs hGf_cd hGf_cs
  obtain ⟨H₂, hH₂_cd, hH₂_cs, hH₂_eq⟩ := gc_mul_tanBesselL2_schwartz_lift r δ m hδ hm
    hψ₂_cd hψ₂_cs hdGf_cd hdGf_cs
  have hH₁_sl := sliceCCInf_of_contDiff_hasCompactSupport hH₁_cd hH₁_cs
  have hH₁_mem : MemLp H₁ 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hH₁_cd.continuous.memLp_of_hasCompactSupport hH₁_cs : MemLp _ 2 volume).restrict _
  have hH₂_sl := sliceCCInf_of_contDiff_hasCompactSupport hH₂_cd hH₂_cs
  have hH₂_mem : MemLp H₂ 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    (hH₂_cd.continuous.memLp_of_hasCompactSupport hH₂_cs : MemLp _ 2 volume).restrict _
  have hχdGt_eq : ∀ w : C87.ChartSpace n, w.2 < 0 →
      (χtd w : ℂ) * C87.partialChart μ G_tot w = H₁ w + H₂ w := fun w hw => by
    rw [hdGt_eq w hw, hH₁_eq w hw, hH₂_eq w hw]; dsimp only [ψ₁, ψ₂]; ring
  let F_χ : C87.ChartSpace n → ℂ := fun y => (χtd y : ℂ) * F_cur y
  have hFχ_sl := sliceCCInf_mul_contDiff hχC_cd hF_sl
  have hFχ_mem : MemLp F_χ 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hχC_cd hχC_cs hF_mem
  -- Step 3: split the commutator integral into `H₁` and `H₂` pieces.
  have hpw_int : ∀ y ∈ C83.W9.HalfSpaceOpen n,
      F_cur y * starRingEnd ℂ
          (b_mult y * T_tan r δ m χtd (C87.partialChart μ G_tot) y -
            T_tan r δ m χtd (fun w => b_mult w * C87.partialChart μ G_tot w) y) =
        F_χ y * starRingEnd ℂ
            (b_mult y * TangentialBesselOp.tanBesselL2 r δ m H₁ y -
              TangentialBesselOp.tanBesselL2 r δ m (fun w => b_mult w * H₁ w) y) +
          F_χ y * starRingEnd ℂ
            (b_mult y * TangentialBesselOp.tanBesselL2 r δ m H₂ y -
              TangentialBesselOp.tanBesselL2 r δ m (fun w => b_mult w * H₂ w) y) := by
    intro y hy
    have hL1 : TangentialBesselOp.tanBesselL2 r δ m
          (fun w => (χtd w : ℂ) * C87.partialChart μ G_tot w) y =
        TangentialBesselOp.tanBesselL2 r δ m H₁ y + TangentialBesselOp.tanBesselL2 r δ m H₂ y := by
      rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm (sliceCCInf_add hH₁_sl hH₂_sl) hχdGt_eq hy]
      exact tanBesselL2_add_halfSpace r δ m hδ hm hH₁_sl hH₂_sl hy
    have hL2 : TangentialBesselOp.tanBesselL2 r δ m
          (fun w => (χtd w : ℂ) * (b_mult w * C87.partialChart μ G_tot w)) y =
        TangentialBesselOp.tanBesselL2 r δ m (fun w => b_mult w * H₁ w) y +
          TangentialBesselOp.tanBesselL2 r δ m (fun w => b_mult w * H₂ w) y := by
      have heq_b : ∀ w : C87.ChartSpace n, w.2 < 0 →
          (χtd w : ℂ) * (b_mult w * C87.partialChart μ G_tot w) =
            b_mult w * H₁ w + b_mult w * H₂ w := fun w hw => by
        rw [← mul_add, ← hχdGt_eq w hw]; ring
      rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm
        (sliceCCInf_add (sliceCCInf_mul_contDiff hb_cd hH₁_sl) (sliceCCInf_mul_contDiff hb_cd hH₂_sl))
        heq_b hy]
      exact tanBesselL2_add_halfSpace r δ m hδ hm
        (sliceCCInf_mul_contDiff hb_cd hH₁_sl) (sliceCCInf_mul_contDiff hb_cd hH₂_sl) hy
    dsimp only [T_tan, F_χ]
    rw [hL1, hL2]
    have hconj_chi : starRingEnd ℂ (χtd y : ℂ) = (χtd y : ℂ) := Complex.conj_ofReal _
    simp only [map_sub, map_add, map_mul, hconj_chi]
    ring
  have hint1 : IntegrableOn (fun y => F_χ y * starRingEnd ℂ
      (b_mult y * TangentialBesselOp.tanBesselL2 r δ m H₁ y -
        TangentialBesselOp.tanBesselL2 r δ m (fun w => b_mult w * H₁ w) y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hFχ_mem.integrable_mul (memLp_conj
      ((memLp_mul_bounded hb_cd hb_cs (memLp_tanBesselL2_halfSpace r m hm hδ hH₁_mem).1).sub
        (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hb_cd hb_cs hH₁_mem)).1))
  have hint2 : IntegrableOn (fun y => F_χ y * starRingEnd ℂ
      (b_mult y * TangentialBesselOp.tanBesselL2 r δ m H₂ y -
        TangentialBesselOp.tanBesselL2 r δ m (fun w => b_mult w * H₂ w) y))
      (C83.W9.HalfSpaceOpen n) volume :=
    hFχ_mem.integrable_mul (memLp_conj
      ((memLp_mul_bounded hb_cd hb_cs (memLp_tanBesselL2_halfSpace r m hm hδ hH₂_mem).1).sub
        (memLp_tanBesselL2_halfSpace r m hm hδ (memLp_mul_bounded hb_cd hb_cs hH₂_mem)).1))
  rw [setIntegral_congr_fun (measurableSet_halfSpaceOpen n) hpw_int,
    integral_add hint1 hint2, Complex.add_re]
  refine (abs_add_le _ _).trans ?_
  -- Step 4: apply `toReal_inner_halfSpace_ratio_comm_tanBessel` to both pieces.
  have hb1 := hCm1 hδ (τ := 1) zero_lt_one hFχ_sl hFχ_mem hH₁_sl hH₁_mem hGf_sl hGf_mem hH₁_eq
  have hb2 := hCm2 hδ (τ := 1) zero_lt_one hFχ_sl hFχ_mem hH₂_sl hH₂_mem hdGf_sl hdGf_mem hH₂_eq
  have hFχ_le : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_χ) ≤
      CχF * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_cur) :=
    hCχF hδ hF_sl hF_mem
  have hGf_le : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f) ≤
      CχW * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) :=
    (toReal_tanBesselL2_halfSpace_mono_le hcomm_le_rp m hrp_le hδ hGf_sl hGf_mem).trans
      ((hCχW hδ hGWa_sl hGWa_mem).trans (mul_le_mul_of_nonneg_left
        (toReal_tanBesselL2_halfSpace_mono_le hrp_le_re m hre_le hδ hGWa_sl hGWa_mem) hCχW0))
  -- Step 5: bound `normSqH (Λ^{r_prev}_δ dG_f)` using `hχ_dGW`.
  have hdGf_le_rp : normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m dG_f) ≤
      normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m dG_f) :=
    toReal_tanBesselL2_halfSpace_mono_le hcomm_le_rp m hrp_le hδ hdGf_sl hdGf_mem
  let t0 : C87.ChartSpace n → ℂ := fun w => dχ w * G_W_a w
  let t1 : Fin (2 * n) → C87.ChartSpace n → ℂ := fun j w => ((χtd w : ℂ) * d_coeff j w) * F_all j w
  let t2 : FormIdx n p q → C87.ChartSpace n → ℂ := fun c w => ((χtd w : ℂ) * e_coeff c w) * G_W_all c w
  have ht0_sl := sliceCCInf_mul_contDiff hdχ_cd hGWa_sl
  have ht1_sl : ∀ j, SliceCCInfOnHalfSpace (t1 j) := fun j =>
    sliceCCInf_mul_contDiff (hχC_cd.mul (hd_cd j)) (hFall j).1
  have ht2_sl : ∀ c, SliceCCInfOnHalfSpace (t2 c) := fun c =>
    sliceCCInf_mul_contDiff (hχC_cd.mul (he_cd c)) (hGWall c).1
  have ht0_mem : MemLp t0 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_mul_bounded hdχ_cd hdχ_cs hGWa_mem
  have ht1_mem : ∀ j, MemLp (t1 j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun j =>
    memLp_mul_bounded (hχC_cd.mul (hd_cd j)) hχC_cs.mul_right (hFall j).2
  have ht2_mem : ∀ c, MemLp (t2 c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
    memLp_mul_bounded (hχC_cd.mul (he_cd c)) hχC_cs.mul_right (hGWall c).2
  have hdGf_decomp : ∀ w : C87.ChartSpace n, w.2 < 0 →
      dG_f w = t0 w + ((∑ j : Fin (2 * n), t1 j w) + ∑ c : FormIdx n p q, t2 c w) := by
    intro w hw
    have hleib := partialChart_mul_leibniz μ ((hχC_cd.differentiable (by simp)) w)
      ((hGWa_cd.differentiable (by simp)) w)
    change dG_f w = dχ w * G_W_a w + (χtd w : ℂ) * C87.partialChart μ G_W_a w at hleib
    rw [hleib, hχ_dGW w hw]
  have hdGf_L_eq : ∀ y ∈ C83.W9.HalfSpaceOpen n,
      TangentialBesselOp.tanBesselL2 r_prev δ m dG_f y =
        TangentialBesselOp.tanBesselL2 r_prev δ m t0 y +
          ((∑ j : Fin (2 * n), TangentialBesselOp.tanBesselL2 r_prev δ m (t1 j) y) +
            ∑ c : FormIdx n p q, TangentialBesselOp.tanBesselL2 r_prev δ m (t2 c) y) := by
    intro y hy
    have hsl1 := sliceCCInf_sum Finset.univ t1 (fun j _ => ht1_sl j)
    have hsl2 := sliceCCInf_sum Finset.univ t2 (fun c _ => ht2_sl c)
    rw [tanBesselL2_eq_of_eqOn_halfSpace r_prev δ m hδ hrp_le
      (sliceCCInf_add ht0_sl (sliceCCInf_add hsl1 hsl2)) hdGf_decomp hy,
      tanBesselL2_add_halfSpace r_prev δ m hδ hrp_le ht0_sl (sliceCCInf_add hsl1 hsl2) hy,
      tanBesselL2_add_halfSpace r_prev δ m hδ hrp_le hsl1 hsl2 hy,
      tanBesselL2_sum_halfSpace r_prev δ m hδ hrp_le Finset.univ t1 (fun j _ => ht1_sl j) hy,
      tanBesselL2_sum_halfSpace r_prev δ m hδ hrp_le Finset.univ t2 (fun c _ => ht2_sl c) hy]
  have hLt0_mem := (memLp_tanBesselL2_halfSpace r_prev m hrp_le hδ ht0_mem).1
  have hLt1_mem : ∀ j, MemLp (TangentialBesselOp.tanBesselL2 r_prev δ m (t1 j)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun j =>
    (memLp_tanBesselL2_halfSpace r_prev m hrp_le hδ (ht1_mem j)).1
  have hLt2_mem : ∀ c, MemLp (TangentialBesselOp.tanBesselL2 r_prev δ m (t2 c)) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := fun c =>
    (memLp_tanBesselL2_halfSpace r_prev m hrp_le hδ (ht2_mem c)).1
  have hLt1_sum_mem : MemLp (fun y => ∑ j : Fin (2 * n),
      TangentialBesselOp.tanBesselL2 r_prev δ m (t1 j) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ (fun j _ => hLt1_mem j)
  have hLt2_sum_mem : MemLp (fun y => ∑ c : FormIdx n p q,
      TangentialBesselOp.tanBesselL2 r_prev δ m (t2 c) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    memLp_sum Finset.univ _ (fun c _ => hLt2_mem c)
  have hLt12_mem : MemLp (fun y => (∑ j : Fin (2 * n),
      TangentialBesselOp.tanBesselL2 r_prev δ m (t1 j) y) +
        ∑ c : FormIdx n p q, TangentialBesselOp.tanBesselL2 r_prev δ m (t2 c) y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    hLt1_sum_mem.add hLt2_sum_mem
  have hdGf_norm : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m dG_f) ≤
      4 * Cdχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) +
        4 * K_d * ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) +
        4 * K_e * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)) := by
    rw [normSqH_congr_halfSpace hdGf_L_eq]
    have h1 := normSqH_add_le hLt0_mem hLt12_mem
    have h2 := normSqH_add_le hLt1_sum_mem hLt2_sum_mem
    have h3 := normSqH_sum_le (fun j => TangentialBesselOp.tanBesselL2 r_prev δ m (t1 j)) hLt1_mem
    have h4 := normSqH_sum_le (fun c => TangentialBesselOp.tanBesselL2 r_prev δ m (t2 c)) hLt2_mem
    have hb0 : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m t0) ≤
        Cdχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) :=
      (hCdχ hδ hGWa_sl hGWa_mem).trans (mul_le_mul_of_nonneg_left
        (toReal_tanBesselL2_halfSpace_mono_le hrp_le_re m hre_le hδ hGWa_sl hGWa_mem) hCdχ0)
    have hb_t1 : ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (t1 j)) ≤
        M_d * ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) := by
      calc ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (t1 j))
          ≤ ∑ j : Fin (2 * n), Cd j * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) :=
            Finset.sum_le_sum fun j _ => hCd j hδ (hFall j).1 (hFall j).2
        _ ≤ ∑ j : Fin (2 * n), M_d * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun j' _ => hCd0 j') (Finset.mem_univ j)) (normSqH_nonneg _)
        _ = M_d * ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) := by
            rw [← Finset.mul_sum]
    have hb_t2 : ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (t2 c)) ≤
        M_e * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)) := by
      calc ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (t2 c))
          ≤ ∑ c : FormIdx n p q, Ce c * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (G_W_all c)) :=
            Finset.sum_le_sum fun c _ => hCe c hδ (hGWall c).1 (hGWall c).2
        _ ≤ ∑ c : FormIdx n p q, Ce c * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
              (toReal_tanBesselL2_halfSpace_mono_le hrp_le_re m hre_le hδ (hGWall c).1 (hGWall c).2) (hCe0 c)
        _ ≤ ∑ c : FormIdx n p q, M_e * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)) :=
            Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (fun c' _ => hCe0 c') (Finset.mem_univ c)) (normSqH_nonneg _)
        _ = M_e * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)) := by
            rw [← Finset.mul_sum]
    have hcard_d : (Fintype.card (Fin (2 * n)) : ℝ) * M_d ≤ K_d := by
      dsimp only [K_d]; rw [add_mul, one_mul]; exact le_add_of_nonneg_right hMd0
    have hcard_e : (Fintype.card (FormIdx n p q) : ℝ) * M_e ≤ K_e := by
      dsimp only [K_e]; rw [add_mul, one_mul]; exact le_add_of_nonneg_right hMe0
    have hsumF_nn : 0 ≤ ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) :=
      Finset.sum_nonneg fun _ _ => normSqH_nonneg _
    have hsumG_nn : 0 ≤ ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)) :=
      Finset.sum_nonneg fun _ _ => normSqH_nonneg _
    have h3' : normSqH (fun y => ∑ j : Fin (2 * n), TangentialBesselOp.tanBesselL2 r_prev δ m (t1 j) y) ≤
        K_d * ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) :=
      h3.trans ((mul_le_mul_of_nonneg_left hb_t1 (Nat.cast_nonneg _)).trans
        ((le_of_eq (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hcard_d hsumF_nn)))
    have h4' : normSqH (fun y => ∑ c : FormIdx n p q, TangentialBesselOp.tanBesselL2 r_prev δ m (t2 c) y) ≤
        K_e * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)) :=
      h4.trans ((mul_le_mul_of_nonneg_left hb_t2 (Nat.cast_nonneg _)).trans
        ((le_of_eq (mul_assoc _ _ _).symm).trans (mul_le_mul_of_nonneg_right hcard_e hsumG_nn)))
    have h0_nn : 0 ≤ Cdχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) :=
      mul_nonneg hCdχ0 (normSqH_nonneg _)
    linarith
  have h1_mul : (4 * 1 : ℝ)⁻¹ * Cm1 *
      normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f) ≤
      (4 : ℝ)⁻¹ * Cm1 * CχW * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) := by
    calc (4 * 1 : ℝ)⁻¹ * Cm1 * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f)
        = ((4 : ℝ)⁻¹ * Cm1) * normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m G_f) := by ring
      _ ≤ ((4 : ℝ)⁻¹ * Cm1) * (CχW * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a)) :=
          mul_le_mul_of_nonneg_left hGf_le (mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 4)) hCm10)
      _ = (4 : ℝ)⁻¹ * Cm1 * CχW * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) := by ring
  have h2_mul : (4 * 1 : ℝ)⁻¹ * Cm2 *
      normSqH (TangentialBesselOp.tanBesselL2 (r + (r - 1 - r_prev)) δ m dG_f) ≤
      (4 : ℝ)⁻¹ * Cm2 *
        (4 * Cdχ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) +
          4 * K_d * ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) +
          4 * K_e * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c))) := by
    have : (4 * 1 : ℝ)⁻¹ * Cm2 = (4 : ℝ)⁻¹ * Cm2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (hdGf_le_rp.trans hdGf_norm) (mul_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 4)) hCm20)
  dsimp only [C₁, C₂, C₃, C₄]
  linarith

/-- Reduces the `L²(Ω, dV_g)` commutator pairing for smooth `u ∈ SmoothDomQ` to the chart
half-space integral sum against `F_k`. -/
private lemma gc_l2Inner_comm_eq_halfSpace_sum {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {χtd η₁ κtd_fn : C87.ChartSpace n → ℝ}
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (hκ_def : ∀ y ∈ sys.Ψ '' sys.Uc, κtd_fn y = η₁ y * sys.tildeKappa y)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ))
    {u : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) (k : Fin (2 * n))
    {Fk : FormIdx n p q → C87.ChartSpace n → ℂ}
    (hFk_cd : ∀ a, ContDiff ℝ ∞ (Fk a)) (hFk_cs : ∀ a, HasCompactSupport (Fk a))
    (hFk_eq : ∀ a (y : C87.ChartSpace n), y.2 ≤ 0 →
      Fk a y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • classicalDir S k u z) a.1 a.2 y) :
    let Φ := TangentialBesselOp.locFormTanBessel S sys r δ m χ u
    let Φs := CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ Φ
    S.l2Inner (partialDirWeak S u k)
        (partialDirWeak S Φs k -
          CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (partialDirWeak S Φ k)) =
      ∑ a : FormIdx n p q,
        ∫ y in C83.W9.HalfSpaceOpen n, Fk a y * starRingEnd ℂ
          ((κtd_fn y : ℂ) * C83.W9.tildeCoeff sys (classicalDir S k Φs) a.1 a.2 y -
            T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
              C83.W9.tildeCoeff sys (classicalDir S k Φ) a.1 a.2 w) y) ∂volume := by
  classical
  intro Φ Φs
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  have hΦ_smQ : Φ ∈ SmoothDomQ S p q :=
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hu
  have hΦs_dpq : Φs ∈ C83.W9.DpqW9 S U p q :=
    CommutatorQ1.tanBesselMetricAdjoint_mem_dpq S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
      hΦ_smQ.1 hq1 hqn fun z hz =>
        (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz.1
          (sys.Uc_sub_Nhd (hU_sub hz.2)) (sys.Uc_sub_Vr (hU_sub hz.2)) _).1 (hΦ_smQ.2 z hz.1)
  have hΦs_smQ : Φs ∈ SmoothDomQ S p q := dpqW9_subset_smoothDomQ sys hU_sub hΦs_dpq
  let u_k := classicalDir S k u
  let Φ_k := classicalDir S k Φ
  let Φs_k := classicalDir S k Φs
  let TsΦk := CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ Φ_k
  have hu_ae : partialDirWeak S u k =ᵐ[S.dVg.restrict S.Ω] u_k :=
    partialDirWeak_eq_ae_classicalDir k hu.1
  have hΦ_ae : partialDirWeak S Φ k =ᵐ[S.dVg.restrict S.Ω] Φ_k :=
    partialDirWeak_eq_ae_classicalDir k hΦ_smQ.1
  have hΦs_ae : partialDirWeak S Φs k =ᵐ[S.dVg.restrict S.Ω] Φs_k :=
    partialDirWeak_eq_ae_classicalDir k hΦs_smQ.1
  have huk_l2 : C83.W9.MemL2Form S u_k := (isWeakCoordDeriv_of_smoothOnClosureW9 S k hu.1).2.1
  have hΦk_l2 : C83.W9.MemL2Form S Φ_k := (isWeakCoordDeriv_of_smoothOnClosureW9 S k hΦ_smQ.1).2.1
  have hΦsk_l2 : C83.W9.MemL2Form S Φs_k := (isWeakCoordDeriv_of_smoothOnClosureW9 S k hΦs_smQ.1).2.1
  have hTs_wk_l2 : C83.W9.MemL2Form S
      (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (partialDirWeak S Φ k)) :=
    gc_tanBesselMetricAdjoint_memL2Form S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
      (partialDirWeak_memL2 S Φ k)
  have hTs_cl_l2 : C83.W9.MemL2Form S TsΦk :=
    gc_tanBesselMetricAdjoint_memL2Form S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hΦk_l2
  -- Step 1: replace all weak derivatives by classical derivatives using `l2Inner_congr_ae` + adjointness.
  have hstep1 : S.l2Inner (partialDirWeak S u k)
      (partialDirWeak S Φs k -
        CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (partialDirWeak S Φ k)) =
      S.l2Inner u_k (Φs_k - TsΦk) := by
    rw [Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_sub_right
        (partialDirWeak_memL2 S u k) (partialDirWeak_memL2 S Φs k) hTs_wk_l2,
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_sub_right huk_l2 hΦsk_l2 hTs_cl_l2]
    have h1 : S.l2Inner (partialDirWeak S u k) (partialDirWeak S Φs k) = S.l2Inner u_k Φs_k :=
      l2Inner_congr_ae hu_ae hΦs_ae
    have h2 : S.l2Inner (partialDirWeak S u k)
        (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ (partialDirWeak S Φ k)) =
        S.l2Inner u_k TsΦk := by
      rw [← CommutatorQ1.l2Inner_locFormTanBessel_eq S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm0
          (partialDirWeak_memL2 S u k) (partialDirWeak_memL2 S Φ k),
        l2Inner_congr_ae Filter.EventuallyEq.rfl hΦ_ae,
        CommutatorQ1.l2Inner_locFormTanBessel_eq S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm0
          (partialDirWeak_memL2 S u k) hΦk_l2,
        l2Inner_congr_ae hu_ae Filter.EventuallyEq.rfl]
    rw [h1, h2]
  rw [hstep1]
  -- Step 2: restrict `S.l2Inner` to `S₀ = S.Ω ∩ tsupport χ` and change variables to `HalfSpaceOpen n`.
  let K : Set (Cn n) := tsupport χ
  have hK_comp : IsCompact K := hχ_cs.isCompact
  have hK_sub : K ⊆ sys.Uc := hχ_sub.trans hU_sub
  let S₀ : Set (Cn n) := S.Ω ∩ K
  have hS₀_meas : MeasurableSet S₀ := S.isOpen_Ω.measurableSet.inter hK_comp.measurableSet
  have hS₀_sub : S₀ ⊆ sys.Uc := Set.inter_subset_right.trans hK_sub
  have hΦ_van : ∀ z ∈ S.Ω, z ∉ K → Φ z = 0 := fun z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc <;> simp [hx, hχ0]
  have hΦs_van : ∀ z ∈ S.Ω, z ∉ K → Φs z = 0 := fun z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc <;> simp [hx, hχ0]
  have hΦk_van : ∀ z ∈ S.Ω, z ∉ K → Φ_k z = 0 := fun z hzΩ hzK => by
    apply FormFiber.ext; intro I J
    have hev : PQForm.coeff Φ I J =ᶠ[𝓝 z] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨S.Ω ∩ Kᶜ,
        (S.isOpen_Ω.inter (isClosed_tsupport χ).isOpen_compl).mem_nhds ⟨hzΩ, hzK⟩,
        fun w hw => by simp [PQForm.coeff, hΦ_van w hw.1 hw.2]⟩
    change C83.W9.fderivLim S.Ω (PQForm.coeff Φ I J) z (coordVec n k) = 0
    rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hzΩ, hev.fderiv_eq]; simp
  have hΦsk_van : ∀ z ∈ S.Ω, z ∉ K → Φs_k z = 0 := fun z hzΩ hzK => by
    apply FormFiber.ext; intro I J
    have hev : PQForm.coeff Φs I J =ᶠ[𝓝 z] 0 :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨S.Ω ∩ Kᶜ,
        (S.isOpen_Ω.inter (isClosed_tsupport χ).isOpen_compl).mem_nhds ⟨hzΩ, hzK⟩,
        fun w hw => by simp [PQForm.coeff, hΦs_van w hw.1 hw.2]⟩
    change C83.W9.fderivLim S.Ω (PQForm.coeff Φs I J) z (coordVec n k) = 0
    rw [C83.W9.fderivLim_eq_of_mem_open S.isOpen_Ω _ hzΩ, hev.fderiv_eq]; simp
  have hTsΦk_van : ∀ z, z ∉ K → TsΦk z = 0 := fun z hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc <;> simp [hx, hχ0]
  have hS₀_eq : S.l2Inner u_k (Φs_k - TsΦk) =
      ∫ z in S₀, S.fiberInner z (u_k z) ((Φs_k - TsΦk) z) ∂S.dVg := by
    rw [C83.W9.Setting.l2Inner, ← integral_indicator S.isOpen_Ω.measurableSet,
      ← integral_indicator hS₀_meas]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hzΩ : z ∈ S.Ω
    · by_cases hzK : z ∈ K
      · simp [S₀, hzΩ, hzK]
      · have h0 : Φs_k z - TsΦk z = 0 := by simp [hΦsk_van z hzΩ hzK, hTsΦk_van z hzK]
        simp [S₀, hzΩ, hzK, C83.W9.Setting.fiberInner, h0, C87.fiberMetricInner_zero_right]
    · simp [S₀, hzΩ]
  -- Chart image of `K = tsupport χ` lies in `tsupport χtd`.
  have hΨK_sub_ts : sys.Ψ '' K ⊆ tsupport χtd := by
    rintro y ⟨z, hzK, rfl⟩
    have hsupp_sub : sys.Ψ '' Function.support χ ⊆ Function.support χtd := by
      rintro w ⟨x, hx, rfl⟩
      have hxUc : x ∈ sys.Uc := hK_sub (subset_tsupport χ hx)
      have hwUc : sys.Ψ x ∈ sys.Ψ '' sys.Uc := ⟨x, hxUc, rfl⟩
      change χtd (sys.Ψ x) ≠ 0
      rw [hχtd_in (sys.Ψ x) hwUc, sys.left_inv x hxUc]
      exact hx
    have hmem_cl : sys.Ψ z ∈ closure (sys.Ψ '' Function.support χ) := by
      have hcont : ContinuousAt sys.Ψ z :=
        (sys.smooth_Ψ.continuousOn).continuousAt (sys.isOpen_Uc.mem_nhds (hK_sub hzK))
      change z ∈ closure (Function.support χ) at hzK
      rw [mem_closure_iff_nhds] at hzK ⊢
      intro t ht
      obtain ⟨x, hx1, hx2⟩ := hzK (sys.Ψ ⁻¹' t) (hcont.preimage_mem_nhds ht)
      exact ⟨sys.Ψ x, hx1, ⟨x, hx2, rfl⟩⟩
    exact closure_mono hsupp_sub hmem_cl
  -- `C_c^∞` lifts of `tildeCoeff sys Φ_k` and `tildeCoeff sys Φs_k` (supported in `K ⊆ U`).
  have hΦk_van_all : ∀ z : Cn n, z ∉ K → (if z ∈ S.Ω then Φ_k z else 0) = 0 := fun z hz => by
    split_ifs with h; exact hΦk_van z h hz; rfl
  -- Actually `Φ_k` and `Φs_k` vanish on `Kᶜ` even outside `S.Ω`? Use a smooth cutoff `ψ_K` = 1 on `K`!
  obtain ⟨ψ_K, hψK_cd, hψK_cs, hψK_sub, _, hψK_one⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact hK_comp hU hχ_sub
  have hΦk_lift_ex := fun a : FormIdx n p q =>
    q1_tildeCoeff_compact_schwartz_lift sys hU_sub hψK_cs.isCompact hψK_sub
      (smoothOnClosureW9_smul_real S hψK_cd (smoothOnClosureW9_classicalDir S k hΦ_smQ.1))
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]) a.1 a.2
  let G_Φk : FormIdx n p q → C87.ChartSpace n → ℂ := fun a => (hΦk_lift_ex a).choose
  have hGΦk_cd : ∀ a, ContDiff ℝ ∞ (G_Φk a) := fun a => (hΦk_lift_ex a).choose_spec.1
  have hGΦk_cs : ∀ a, HasCompactSupport (G_Φk a) := fun a => (hΦk_lift_ex a).choose_spec.2.1
  have hGΦk_eq : ∀ a (w : C87.ChartSpace n), w.2 < 0 →
      G_Φk a w = C83.W9.tildeCoeff sys Φ_k a.1 a.2 w := by
    intro a w hw
    dsimp only [G_Φk]
    rw [(hΦk_lift_ex a).choose_spec.2.2 w hw.le]
    by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
    · simp only [C83.W9.tildeCoeff, hwUc, hw.le, and_self, ↓reduceIte]
      refine coeffIJ_congr_at sys a.1 a.2 ?_
      have hzUc := sys.mapsTo_Ψinv hwUc
      have hzΩ : sys.Ψinv w ∈ S.Ω :=
        (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc)).mpr (by rw [sys.r_Ψinv hwUc]; exact hw)
      by_cases hzK : sys.Ψinv w ∈ K
      · simp [hψK_one _ hzK, Φ_k]
      · simp [Φ_k, hΦk_van _ hzΩ hzK]
    · simp [C83.W9.tildeCoeff, hwUc]
  have hΦsk_lift_ex := fun a : FormIdx n p q =>
    q1_tildeCoeff_compact_schwartz_lift sys hU_sub hψK_cs.isCompact hψK_sub
      (smoothOnClosureW9_smul_real S hψK_cd (smoothOnClosureW9_classicalDir S k hΦs_smQ.1))
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]) a.1 a.2
  let G_Φsk : FormIdx n p q → C87.ChartSpace n → ℂ := fun a => (hΦsk_lift_ex a).choose
  have hGΦsk_cd : ∀ a, ContDiff ℝ ∞ (G_Φsk a) := fun a => (hΦsk_lift_ex a).choose_spec.1
  have hGΦsk_cs : ∀ a, HasCompactSupport (G_Φsk a) := fun a => (hΦsk_lift_ex a).choose_spec.2.1
  have hGΦsk_eq : ∀ a (w : C87.ChartSpace n), w.2 < 0 →
      G_Φsk a w = C83.W9.tildeCoeff sys Φs_k a.1 a.2 w := by
    intro a w hw
    dsimp only [G_Φsk]
    rw [(hΦsk_lift_ex a).choose_spec.2.2 w hw.le]
    by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
    · simp only [C83.W9.tildeCoeff, hwUc, hw.le, and_self, ↓reduceIte]
      refine coeffIJ_congr_at sys a.1 a.2 ?_
      have hzUc := sys.mapsTo_Ψinv hwUc
      have hzΩ : sys.Ψinv w ∈ S.Ω :=
        (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc)).mpr (by rw [sys.r_Ψinv hwUc]; exact hw)
      by_cases hzK : sys.Ψinv w ∈ K
      · simp [hψK_one _ hzK, Φs_k]
      · simp [Φs_k, hΦsk_van _ hzΩ hzK]
    · simp [C83.W9.tildeCoeff, hwUc]
  -- Match `tanBesselL2` inside `TsΦk` with `T_tan r δ m χtd (κtd_fn * tildeCoeff sys Φ_k)`.
  let v_Φk : PQForm n p q := fun z =>
    if z ∈ sys.Uc then ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • Φ_k z else 0
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  have htan_Ts_eq : ∀ (a : FormIdx n p q) (y : C87.ChartSpace n), y.2 < 0 →
      TangentialBesselOp.tanBesselL2 r δ m (C83.W9.tildeCoeff sys v_Φk a.1 a.2) y =
        TangentialBesselOp.tanBesselL2 r δ m
          (fun w => (χtd w : ℂ) * ((κtd_fn w : ℂ) * C83.W9.tildeCoeff sys Φ_k a.1 a.2 w)) y := by
    intro a y hy
    let G_in : C87.ChartSpace n → ℂ := fun w => (χtd w : ℂ) * ((κtd_fn w : ℂ) * G_Φk a w)
    have hGin_sl := sliceCCInf_of_contDiff_hasCompactSupport
      (hχC_cd.mul (hκC_cd.mul (hGΦk_cd a))) hχC_cs.mul_right
    have heq1 : ∀ w : C87.ChartSpace n, w.2 < 0 → C83.W9.tildeCoeff sys v_Φk a.1 a.2 w = G_in w := by
      intro w hw
      dsimp only [G_in]
      rw [hGΦk_eq a w hw]
      by_cases hwUc : w ∈ sys.Ψ '' sys.Uc
      · have hzUc := sys.mapsTo_Ψinv hwUc
        simp only [C83.W9.tildeCoeff, hwUc, hw.le, and_self, ↓reduceIte]
        by_cases hwts : w ∈ tsupport χtd
        · have hκw : κtd_fn w = sys.tildeKappa w := by rw [hκ_def w hwUc, hη₁_ts w hwts, one_mul]
          have hχw : χtd w = χ (sys.Ψinv w) := hχtd_in w hwUc
          have hsm : sys.coeffIJ v_Φk a.1 a.2 (sys.Ψinv w) =
              ((sys.tildeKappa w * χ (sys.Ψinv w) : ℝ) : ℂ) * sys.coeffIJ Φ_k a.1 a.2 (sys.Ψinv w) := by
            rw [← coeffIJ_smul_at sys _ Φ_k a.1 a.2 (sys.Ψinv w)]
            refine coeffIJ_congr_at sys a.1 a.2 ?_
            simp [v_Φk, hzUc, sys.right_inv hwUc]
          rw [hsm, hκw, hχw]; push_cast; ring
        · have hχ0 : χtd w = 0 := image_eq_zero_of_notMem_tsupport hwts
          have hχz0 : χ (sys.Ψinv w) = 0 := by rwa [← hχtd_in w hwUc]
          have hv0 : v_Φk (sys.Ψinv w) = 0 := by simp [v_Φk, hzUc, hχz0]
          rw [coeffIJ_zero_at sys v_Φk a.1 a.2 hv0, hχ0]; simp
      · simp [C83.W9.tildeCoeff, hwUc, hχtd_out w hwUc]
    have heq2 : ∀ w : C87.ChartSpace n, w.2 < 0 →
        (χtd w : ℂ) * ((κtd_fn w : ℂ) * C83.W9.tildeCoeff sys Φ_k a.1 a.2 w) = G_in w := fun w hw => by
      dsimp only [G_in]; rw [hGΦk_eq a w hw]
    rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 hGin_sl heq1 hy,
      tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 hGin_sl heq2 hy]
  -- Apply change of variables on `S₀`.
  have hLeft : ∀ z ∈ sys.Uc, sys.Ψinv (sys.Ψ z) = z := sys.left_inv
  have hRight : ∀ y ∈ sys.Ψ '' sys.Uc, sys.Ψ (sys.Ψinv y) = y := fun _ hy => sys.right_inv hy
  have hMapsΨ : Set.MapsTo sys.Ψinv (sys.Ψ '' sys.Uc) sys.Uc := sys.mapsTo_Ψinv
  have hκ_meas : AEMeasurable (fun z => ENNReal.ofReal (S.kappa z)) (volume.restrict S₀) :=
    (((continuousOn_kappa S).mono (Set.inter_subset_left.trans subset_closure)).aemeasurable
      hS₀_meas).ennreal_ofReal
  obtain ⟨κ₀, _, hκ₀_pos, _, hκ_bdd⟩ := W9KohnNirenberg.kappa_bounds_closure S
  have hκ_nonneg : ∀ z ∈ S₀, 0 ≤ S.kappa z := fun z hz =>
    le_trans hκ₀_pos.le (hκ_bdd z (subset_closure hz.1)).1
  have hΨ_img_S₀ : sys.Ψ '' S₀ ⊆ C83.W9.HalfSpaceOpen n := by
    rintro y ⟨z, ⟨hzΩ, hzK⟩, rfl⟩
    change (sys.Ψ z).2 < 0
    rw [sys.last_eq_r z (hK_sub hzK), ← S.isDefining_r.mem_iff z (sys.Uc_sub_Vr (hK_sub hzK))]
    exact hzΩ
  have hΨ_img_meas : MeasurableSet (sys.Ψ '' S₀) :=
    Catlin.Standard.Calculus.ChangeOfVariables.measurableSet_image_of_diffeo
      sys.isOpen_image sys.smooth_Ψinv.continuousOn (Set.mapsTo_image sys.Ψ sys.Uc)
      hLeft hRight hS₀_meas hS₀_sub
  rw [hS₀_eq]
  have := isAddHaar_chartSpace n
  have hch := Catlin.Standard.Calculus.ChangeOfVariables.integral_withDensity_equiv_eq_integral_inv_complex
    (C87.cnToChartCLE S.hn) (measurePreserving_cnToChartCLE S.hn)
    sys.isOpen_image (sys.smooth_Ψinv.differentiableOn (by simp))
    (Set.mapsTo_image sys.Ψ sys.Uc) hMapsΨ hLeft hRight hS₀_meas hS₀_sub hκ_meas hκ_nonneg
    (fun z => S.fiberInner z (u_k z) ((Φs_k - TsΦk) z))
  rw [C83.W9.Setting.dVg, hch]
  trans (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, Fk a y * starRingEnd ℂ
          ((κtd_fn y : ℂ) * C83.W9.tildeCoeff sys Φs_k a.1 a.2 y -
            T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * C83.W9.tildeCoeff sys Φ_k a.1 a.2 w) y)
          ∂volume)
  · refine setIntegral_congr_fun hΨ_img_meas fun y hy => ?_
    have hz_inv : sys.Ψinv y ∈ S₀ := by
      rcases hy with ⟨z, hz, rfl⟩; rwa [sys.left_inv z (hS₀_sub hz)]
    have hz_Uc : sys.Ψinv y ∈ sys.Uc := hS₀_sub hz_inv
    have hy_Uc : y ∈ sys.Ψ '' sys.Uc := Set.image_mono hS₀_sub hy
    have hy_lt : y.2 < 0 := hΨ_img_S₀ hy
    have hy_ts : y ∈ tsupport χtd := hΨK_sub_ts ⟨sys.Ψinv y, hz_inv.2, hRight y hy_Uc⟩
    have hκy : κtd_fn y = sys.tildeKappa y := by rw [hκ_def y hy_Uc, hη₁_ts y hy_ts, one_mul]
    have hκ_pos : 0 < sys.tildeKappa y := sys.tildeKappa_pos hy_Uc
    rw [sys.fiberInner_eq_orthoInner u_k (Φs_k - TsΦk) hz_Uc, C87.orthoInner]
    change (∑ I, ∑ J, sys.coeffIJ u_k I J (sys.Ψinv y) *
        starRingEnd ℂ (sys.coeffIJ (Φs_k - TsΦk) I J (sys.Ψinv y))) * (sys.tildeKappa y : ℂ) = _
    rw [← Fintype.sum_prod_type', Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hFk_y : Fk a y = sys.coeffIJ u_k a.1 a.2 (sys.Ψinv y) := by
      rw [hFk_eq a y hy_lt.le]
      simp only [C83.W9.tildeCoeff, hy_Uc, hy_lt.le, and_self, ↓reduceIte]
      exact coeffIJ_congr_at sys a.1 a.2 (by simp [hχ_eq _ hz_inv.2, u_k])
    have hsub_coeff : sys.coeffIJ (Φs_k - TsΦk) a.1 a.2 (sys.Ψinv y) =
        sys.coeffIJ Φs_k a.1 a.2 (sys.Ψinv y) - sys.coeffIJ TsΦk a.1 a.2 (sys.Ψinv y) := by
      change (C87.frameCoeff (fun b => sys.L b (sys.Ψinv y))
        (Φs_k (sys.Ψinv y) - TsΦk (sys.Ψinv y))).coeff a.1 a.2 = _
      rw [sub_eq_add_neg, C87.frameCoeff_add, ← neg_one_smul ℂ (TsΦk (sys.Ψinv y)),
        C87.frameCoeff_smul]
      simp [FormFiber.coeff, sub_eq_add_neg]; rfl
    have hTs_y : (sys.tildeKappa y : ℂ) * sys.coeffIJ TsΦk a.1 a.2 (sys.Ψinv y) =
        T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * C83.W9.tildeCoeff sys Φ_k a.1 a.2 w) y := by
      dsimp only [TsΦk, CommutatorQ1.tanBesselMetricAdjoint]
      rw [coeffIJ_ofCoeff_pqForm sys hz_Uc]
      simp only [hz_Uc, ↓reduceIte, hRight y hy_Uc]
      have hv_eq : (fun z => if z ∈ sys.Uc then
          ((sys.tildeKappa (sys.Ψ z) * χ z : ℝ) : ℂ) • Φ_k z else 0) = v_Φk := rfl
      rw [hv_eq, htan_Ts_eq a y hy_lt]
      dsimp only [T_tan]
      rw [hχtd_in y hy_Uc]
      have hκ_ne : (sys.tildeKappa y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
      field_simp [hκ_ne]
    have htc_Φsk : C83.W9.tildeCoeff sys Φs_k a.1 a.2 y = sys.coeffIJ Φs_k a.1 a.2 (sys.Ψinv y) := by
      simp [C83.W9.tildeCoeff, hy_Uc, hy_lt.le]
    rw [hFk_y, hsub_coeff, htc_Φsk, hκy]
    have hconj_κ : starRingEnd ℂ (sys.tildeKappa y : ℂ) = (sys.tildeKappa y : ℂ) := Complex.conj_ofReal _
    rw [← hTs_y, map_sub, map_sub, map_mul, map_mul, hconj_κ]
    ring
  -- Extend integral from `sys.Ψ '' S₀` to `HalfSpaceOpen n`.
  have hcongr_H :
      (∫ y in sys.Ψ '' S₀, ∑ a : FormIdx n p q, Fk a y * starRingEnd ℂ
          ((κtd_fn y : ℂ) * C83.W9.tildeCoeff sys Φs_k a.1 a.2 y -
            T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * C83.W9.tildeCoeff sys Φ_k a.1 a.2 w) y)
          ∂volume) =
        ∫ y in C83.W9.HalfSpaceOpen n, ∑ a : FormIdx n p q, Fk a y * starRingEnd ℂ
          ((κtd_fn y : ℂ) * C83.W9.tildeCoeff sys Φs_k a.1 a.2 y -
            T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * C83.W9.tildeCoeff sys Φ_k a.1 a.2 w) y)
          ∂volume := by
    rw [← integral_indicator hΨ_img_meas, ← integral_indicator (measurableSet_halfSpaceOpen n)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    by_cases hyH : y ∈ C83.W9.HalfSpaceOpen n
    · by_cases hyimg : y ∈ sys.Ψ '' S₀
      · simp [hyH, hyimg]
      · have h0_Φsk : ∀ a : FormIdx n p q, C83.W9.tildeCoeff sys Φs_k a.1 a.2 y = 0 := by
          intro a
          by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
          · have hzUc := sys.mapsTo_Ψinv hyUc
            have hzΩ : sys.Ψinv y ∈ S.Ω :=
              (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc)).mpr (by rw [sys.r_Ψinv hyUc]; exact hyH)
            have hz_notK : sys.Ψinv y ∉ K := fun hm =>
              hyimg ⟨sys.Ψinv y, ⟨hzΩ, hm⟩, hRight y hyUc⟩
            have hylt : y.2 < 0 := hyH
            simp only [C83.W9.tildeCoeff, hyUc, hylt.le, and_self, ↓reduceIte]
            exact coeffIJ_zero_at sys Φs_k a.1 a.2 (hΦsk_van _ hzΩ hz_notK)
          · simp [C83.W9.tildeCoeff, hyUc]
        have hχ0 : χtd y = 0 := by
          by_cases hyUc : y ∈ sys.Ψ '' sys.Uc
          · have hzUc := sys.mapsTo_Ψinv hyUc
            have hzΩ : sys.Ψinv y ∈ S.Ω :=
              (S.isDefining_r.mem_iff _ (sys.Uc_sub_Vr hzUc)).mpr (by rw [sys.r_Ψinv hyUc]; exact hyH)
            have hz_notK : sys.Ψinv y ∉ K := fun hm =>
              hyimg ⟨sys.Ψinv y, ⟨hzΩ, hm⟩, hRight y hyUc⟩
            rw [hχtd_in y hyUc]
            exact image_eq_zero_of_notMem_tsupport hz_notK
          · exact hχtd_out y hyUc
        simp [hyH, hyimg, h0_Φsk, T_tan, hχ0]
    · have hy_not : y ∉ sys.Ψ '' S₀ := fun h => hyH (hΨ_img_S₀ h)
      simp [hyH, hy_not]
  rw [hcongr_H]
  refine integral_finsetSum Finset.univ fun a _ => ?_
  have hFka_mem : MemLp (Fk a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    ((hFk_cd a).continuous.memLp_of_hasCompactSupport (hFk_cs a) : MemLp _ 2 volume).restrict _
  have h1_mem : MemLp (fun y => (κtd_fn y : ℂ) * C83.W9.tildeCoeff sys Φs_k a.1 a.2 y) 2
      (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    have hlift_mem : MemLp (fun y => (κtd_fn y : ℂ) * G_Φsk a y) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_mul_bounded hκC_cd hκC_cs
        (((hGΦsk_cd a).continuous.memLp_of_hasCompactSupport (hGΦsk_cs a) : MemLp _ 2 volume).restrict _)
    refine hlift_mem.ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_halfSpaceOpen n)] with y hy
    rw [hGΦsk_eq a y hy]
  have h2_mem : MemLp (T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
      C83.W9.tildeCoeff sys Φ_k a.1 a.2 w)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) := by
    have hlift_mem : MemLp (T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * G_Φk a w)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
        (memLp_mul_bounded hκC_cd hκC_cs
          (((hGΦk_cd a).continuous.memLp_of_hasCompactSupport (hGΦk_cs a) : MemLp _ 2 volume).restrict _))
    refine hlift_mem.ae_eq ?_
    filter_upwards [ae_restrict_mem (measurableSet_halfSpaceOpen n)] with y hy
    dsimp only [T_tan]
    have hGin_sl := sliceCCInf_of_contDiff_hasCompactSupport
      (hχC_cd.mul (hκC_cd.mul (hGΦk_cd a))) hχC_cs.mul_right
    congr 1
    exact (tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 hGin_sl
      (fun w hw => by rw [hGΦk_eq a w hw]) hy).symm
  exact hFka_mem.integrable_mul (memLp_conj (h1_mem.sub h2_mem))

/-- Pointwise algebraic decomposition on `{y.2 < 0}` of the commutator integrand into Type I
(cutoff derivative), Type III (`[b, T_tan]` on `∂_{y_μ} G_tot`), and four Type II (zero-order)
sums. -/
private lemma gc_comm_integrand_decomp {n p q : ℕ} {S : C83.W9.Setting n}
    (sys : C83.W9.AdmissibleSystem S) {U : Set (Cn n)} (hU_sub : U ⊆ sys.Uc)
    {χ : Cn n → ℝ} (hχ_sub : tsupport χ ⊆ U)
    {χtd η₁ κtd_fn κtd_inv : C87.ChartSpace n → ℝ}
    (hχtd_cd : ContDiff ℝ ∞ χtd) (_hχtd_cs : HasCompactSupport χtd)
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hχtd_ts : tsupport χtd ⊆ sys.Ψ '' sys.Uc)
    (hη₁_cd : ContDiff ℝ ∞ η₁) (hη₁_cs : HasCompactSupport η₁)
    (hη₁_sub : tsupport η₁ ⊆ sys.Ψ '' sys.Uc)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (hκi_cd : ContDiff ℝ ∞ κtd_inv) (_hκi_cs : HasCompactSupport κtd_inv)
    (hκ_inv : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1)
    (r : ℝ) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) (hm0 : r ≤ (2 * m : ℝ))
    {Φ Φs : PQForm n p q}
    (hΦ_sm : C83.W9.SmoothOnClosureW9 S.Ω Φ) (hΦ_van : ∀ z ∈ S.Ω, z ∉ tsupport χ → Φ z = 0)
    (hΦs_sm : C83.W9.SmoothOnClosureW9 S.Ω Φs) (hΦs_van : ∀ z ∈ S.Ω, z ∉ tsupport χ → Φs z = 0)
    {G_Φ T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ}
    (hGΦ_cd : ∀ b, ContDiff ℝ ∞ (G_Φ b)) (_hGΦ_cs : ∀ b, HasCompactSupport (G_Φ b))
    (hTG_cd : ∀ b, ContDiff ℝ ∞ (T_Gtot b)) (_hTG_cs : ∀ b, HasCompactSupport (T_Gtot b))
    (hTG_out : ∀ b y, y ∉ tsupport χtd → T_Gtot b y = 0)
    (hGΦ_tc : ∀ b (y : C87.ChartSpace n), y.2 < 0 → G_Φ b y = C83.W9.tildeCoeff sys Φ b.1 b.2 y)
    (hΦs_tc : ∀ b (y : C87.ChartSpace n), y.2 < 0 →
      (κtd_inv y : ℂ) * T_Gtot b y = C83.W9.tildeCoeff sys Φs b.1 b.2 y)
    (hTG_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 →
      T_Gtot b y = T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * G_Φ b w) y)
    (k : Fin (2 * n)) (a : FormIdx n p q) {y : C87.ChartSpace n} (hy : y.2 < 0) :
    let G_tot : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w => (κtd_fn w : ℂ) * G_Φ b w
    let b_coeff : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ w =>
      open Classical in if w ∈ sys.Ψ '' sys.Uc then
        ((η₁ w * C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv w) (coordVec n k))) : ℂ) else 0
    let c_coeff : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
      open Classical in if w ∈ sys.Ψ '' sys.Uc then
        -(η₁ w : ℂ) * gc_frameDerivMat sys k a b (sys.Ψinv w) else 0
    let ψ₁ : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ w =>
      (κtd_fn w : ℂ) * b_coeff μ w * C87.partialChart μ (fun z => (κtd_inv z : ℂ)) w
    let ψ₂ : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ w =>
      b_coeff μ w * C87.partialChart μ (fun z => (κtd_fn z : ℂ)) w
    let ψ₃ : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w =>
      -((κtd_fn w : ℂ) * c_coeff b w)
    (κtd_fn y : ℂ) * C83.W9.tildeCoeff sys (classicalDir S k Φs) a.1 a.2 y -
        T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
          C83.W9.tildeCoeff sys (classicalDir S k Φ) a.1 a.2 w) y =
      (∑ μ : Fin (2 * n), b_coeff μ y *
        (C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y -
          T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y)) +
      (∑ μ : Fin (2 * n),
        (b_coeff μ y * T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y -
          T_tan r δ m χtd (fun w => b_coeff μ w * C87.partialChart μ (G_tot a) w) y)) +
      (∑ μ : Fin (2 * n), ψ₁ μ y * T_tan r δ m χtd (G_tot a) y) +
      (∑ b : FormIdx n p q, c_coeff b y * T_tan r δ m χtd (G_tot b) y) +
      (∑ μ : Fin (2 * n), (η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₂ μ w * G_Φ a w) y) +
      (∑ b : FormIdx n p q, (η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₃ b w * G_Φ b w) y) := by
  classical
  intro G_tot b_coeff c_coeff ψ₁ ψ₂ ψ₃
  have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
  have hκC_cd : ContDiff ℝ ∞ (fun w => (κtd_fn w : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun w => (κtd_fn w : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  have hκiC_cd : ContDiff ℝ ∞ (fun w => (κtd_inv w : ℂ)) := Complex.ofRealCLM.contDiff.comp hκi_cd
  have hχC_cd : ContDiff ℝ ∞ (fun w => (χtd w : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  -- Smoothness and compact support of `b_coeff`, `c_coeff`, `ψ₂`, `ψ₃`, `G_tot`.
  have hb_cd_cs : ∀ μ, ContDiff ℝ ∞ (b_coeff μ) ∧ HasCompactSupport (b_coeff μ) := by
    intro μ
    have hf : ContDiffOn ℝ ∞ (fun w =>
        (C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv w) (coordVec n k)) : ℂ)) (sys.Ψ '' sys.Uc) := by
      have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ sys.Ψ z (coordVec n k)) sys.Uc :=
        (sys.smooth_Ψ.fderiv_of_isOpen sys.isOpen_Uc (by simp)).clm_apply contDiffOn_const
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((C87.chartCoordCLM n μ).contDiff.comp_contDiffOn
          (hfd.comp sys.smooth_Ψinv sys.mapsTo_Ψinv))
    have h := gc_contDiff_zeroExt_mul_cutoff sys.isOpen_image hη₁_cd hη₁_cs hη₁_sub hf
    have heq : b_coeff μ = fun w => if w ∈ sys.Ψ '' sys.Uc then
        (η₁ w : ℂ) * (C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv w) (coordVec n k)) : ℂ) else 0 := by
      funext w; by_cases hw : w ∈ sys.Ψ '' sys.Uc <;> simp only [b_coeff, hw, ↓reduceIte]
    rwa [heq]
  have hc_cd_cs : ∀ b, ContDiff ℝ ∞ (c_coeff b) ∧ HasCompactSupport (c_coeff b) := by
    intro b
    have hf : ContDiffOn ℝ ∞ (fun w => -gc_frameDerivMat sys k a b (sys.Ψinv w)) (sys.Ψ '' sys.Uc) :=
      ((gc_contDiffOn_frameDerivMat sys k a b).comp sys.smooth_Ψinv sys.mapsTo_Ψinv).neg
    have h := gc_contDiff_zeroExt_mul_cutoff sys.isOpen_image hη₁_cd hη₁_cs hη₁_sub hf
    have heq : c_coeff b = fun w => if w ∈ sys.Ψ '' sys.Uc then
        (η₁ w : ℂ) * (-gc_frameDerivMat sys k a b (sys.Ψinv w)) else 0 := by
      funext w; by_cases hw : w ∈ sys.Ψ '' sys.Uc <;> simp only [c_coeff, hw, ↓reduceIte, neg_mul, mul_neg]
    rwa [heq]
  have hGt_cd : ∀ b, ContDiff ℝ ∞ (G_tot b) := fun b => hκC_cd.mul (hGΦ_cd b)
  have hGt_cs : ∀ b, HasCompactSupport (G_tot b) := fun b => hκC_cs.mul_right
  -- Part 1: expand `(κtd_fn y : ℂ) * tildeCoeff sys (classicalDir S k Φs) a y`.
  have hΦs_fwd := gc_tildeCoeff_classicalDir_eq sys hU_sub hχ_sub hχtd_in hχtd_out hχtd_ts hη₁_ts
    hΦs_sm hΦs_van (V := fun b w => (κtd_inv w : ℂ) * T_Gtot b w) hΦs_tc k a hy
  have hκ_mul_TG : ∀ b, (κtd_fn y : ℂ) * ((κtd_inv y : ℂ) * T_Gtot b y) = T_tan r δ m χtd (G_tot b) y := by
    intro b
    by_cases hyts : y ∈ tsupport χtd
    · have h1 : (κtd_fn y : ℂ) * (κtd_inv y : ℂ) = 1 := by exact_mod_cast hκ_inv y hyts
      rw [← mul_assoc, h1, one_mul, hTG_eq b y hy]
    · have h0 := hTG_out b y hyts
      have hχ0 : χtd y = 0 := image_eq_zero_of_notMem_tsupport hyts
      simp [h0, T_tan, hχ0]
  have hκ_mul_dTG : ∀ μ, (κtd_fn y : ℂ) * ((κtd_inv y : ℂ) * C87.partialChart μ (T_Gtot a) y) =
      C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y := by
    intro μ
    have hev_TG : T_Gtot a =ᶠ[𝓝 y] T_tan r δ m χtd (G_tot a) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, hTG_eq a⟩
    have hpc_eq : C87.partialChart μ (T_Gtot a) y =
        C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y := by
      simp [C87.partialChart, hev_TG.fderiv_eq]
    by_cases hyts : y ∈ tsupport χtd
    · have h1 : (κtd_fn y : ℂ) * (κtd_inv y : ℂ) = 1 := by exact_mod_cast hκ_inv y hyts
      rw [← mul_assoc, h1, one_mul, hpc_eq]
    · have hev0 : T_Gtot a =ᶠ[𝓝 y] 0 := Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨(tsupport χtd)ᶜ, (isClosed_tsupport χtd).isOpen_compl.mem_nhds hyts, fun w hw => hTG_out a w hw⟩
      have hd0 : C87.partialChart μ (T_Gtot a) y = 0 := by simp [C87.partialChart, hev0.fderiv_eq]
      rw [← hpc_eq, hd0]; ring
  have hPart1 : (κtd_fn y : ℂ) * C83.W9.tildeCoeff sys (classicalDir S k Φs) a.1 a.2 y =
      (∑ μ : Fin (2 * n), b_coeff μ y * C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y) +
      (∑ μ : Fin (2 * n), ψ₁ μ y * T_tan r δ m χtd (G_tot a) y) +
      (∑ b : FormIdx n p q, c_coeff b y * T_tan r δ m χtd (G_tot b) y) := by
    rw [hΦs_fwd, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hleib : ∀ μ, C87.partialChart μ (fun w => (κtd_inv w : ℂ) * T_Gtot a w) y =
        C87.partialChart μ (fun z => (κtd_inv z : ℂ)) y * T_Gtot a y +
          (κtd_inv y : ℂ) * C87.partialChart μ (T_Gtot a) y := fun μ =>
      partialChart_mul_leibniz μ ((hκiC_cd.differentiable (by simp)) y)
        (((hTG_cd a).differentiable (by simp)) y)
    have hsum1 : (∑ μ : Fin (2 * n), (κtd_fn y : ℂ) *
          (b_coeff μ y * C87.partialChart μ (fun w => (κtd_inv w : ℂ) * T_Gtot a w) y)) =
        (∑ μ : Fin (2 * n), b_coeff μ y * C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y) +
          ∑ μ : Fin (2 * n), ψ₁ μ y * T_tan r δ m χtd (G_tot a) y := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hleib μ, mul_add, mul_add]
      have ha1 : (κtd_fn y : ℂ) * (b_coeff μ y * ((κtd_inv y : ℂ) * C87.partialChart μ (T_Gtot a) y)) =
          b_coeff μ y * ((κtd_fn y : ℂ) * ((κtd_inv y : ℂ) * C87.partialChart μ (T_Gtot a) y)) := by ring
      rw [ha1, hκ_mul_dTG μ, hTG_eq a y hy]
      dsimp only [ψ₁]; ring
    have hsum2 : (∑ b : FormIdx n p q, (κtd_fn y : ℂ) * (c_coeff b y * ((κtd_inv y : ℂ) * T_Gtot b y))) =
        ∑ b : FormIdx n p q, c_coeff b y * T_tan r δ m χtd (G_tot b) y := by
      refine Finset.sum_congr rfl fun b _ => ?_
      have ha2 : (κtd_fn y : ℂ) * (c_coeff b y * ((κtd_inv y : ℂ) * T_Gtot b y)) =
          c_coeff b y * ((κtd_fn y : ℂ) * ((κtd_inv y : ℂ) * T_Gtot b y)) := by ring
      rw [ha2, hκ_mul_TG b]
    rw [hsum1, hsum2]
  -- Part 2: expand `T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * tildeCoeff sys (classicalDir S k Φ) a w) y`.
  let g1 : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ w => b_coeff μ w * C87.partialChart μ (G_tot a) w
  let g2 : Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ w => -(ψ₂ μ w * G_Φ a w)
  let g3 : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w => -(ψ₃ b w * G_Φ b w)
  have hg1_sl : ∀ μ, SliceCCInfOnHalfSpace (g1 μ) := fun μ =>
    sliceCCInf_of_contDiff_hasCompactSupport
      ((hb_cd_cs μ).1.mul (((hGt_cd a).fderiv_right (by simp)).clm_apply contDiff_const))
      (hb_cd_cs μ).2.mul_right
  have hg2_sl : ∀ μ, SliceCCInfOnHalfSpace (g2 μ) := fun μ =>
    sliceCCInf_of_contDiff_hasCompactSupport
      ((((hb_cd_cs μ).1.mul ((hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const)).mul (hGΦ_cd a)).neg)
      (((hb_cd_cs μ).2.mul_right).mul_right).neg
  have hg3_sl : ∀ b, SliceCCInfOnHalfSpace (g3 b) := fun b =>
    sliceCCInf_of_contDiff_hasCompactSupport
      (((hκC_cd.mul (hc_cd_cs b).1).neg.mul (hGΦ_cd b)).neg)
      (((hκC_cs.mul_right).neg).mul_right).neg
  let g_rhs : C87.ChartSpace n → ℂ := fun w =>
    (∑ μ : Fin (2 * n), g1 μ w) + (∑ μ : Fin (2 * n), g2 μ w) + (∑ b : FormIdx n p q, g3 b w)
  have hg_rhs_sl : SliceCCInfOnHalfSpace g_rhs :=
    sliceCCInf_add (sliceCCInf_add (sliceCCInf_sum Finset.univ g1 fun μ _ => hg1_sl μ)
      (sliceCCInf_sum Finset.univ g2 fun μ _ => hg2_sl μ)) (sliceCCInf_sum Finset.univ g3 fun b _ => hg3_sl b)
  have hΦ_pw : ∀ w : C87.ChartSpace n, w.2 < 0 →
      (κtd_fn w : ℂ) * C83.W9.tildeCoeff sys (classicalDir S k Φ) a.1 a.2 w = g_rhs w := by
    intro w hw
    have hfwd := gc_tildeCoeff_classicalDir_eq sys hU_sub hχ_sub hχtd_in hχtd_out hχtd_ts hη₁_ts
      hΦ_sm hΦ_van (V := G_Φ) hGΦ_tc k a hw
    rw [hfwd, mul_add, Finset.mul_sum, Finset.mul_sum]
    have hleib : ∀ μ, (κtd_fn w : ℂ) * C87.partialChart μ (G_Φ a) w =
        C87.partialChart μ (G_tot a) w - C87.partialChart μ (fun z => (κtd_fn z : ℂ)) w * G_Φ a w := by
      intro μ
      have h := partialChart_mul_leibniz μ ((hκC_cd.differentiable (by simp)) w)
        (((hGΦ_cd a).differentiable (by simp)) w)
      change C87.partialChart μ (G_tot a) w = _ at h
      linear_combination -h
    have hs1 : (∑ μ : Fin (2 * n), (κtd_fn w : ℂ) * (b_coeff μ w * C87.partialChart μ (G_Φ a) w)) =
        (∑ μ : Fin (2 * n), g1 μ w) + ∑ μ : Fin (2 * n), g2 μ w := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have h1 : (κtd_fn w : ℂ) * (b_coeff μ w * C87.partialChart μ (G_Φ a) w) =
          b_coeff μ w * ((κtd_fn w : ℂ) * C87.partialChart μ (G_Φ a) w) := by ring
      rw [h1, hleib μ]
      dsimp only [g1, g2, ψ₂]; ring
    have hs2 : (∑ b : FormIdx n p q, (κtd_fn w : ℂ) * (c_coeff b w * G_Φ b w)) =
        ∑ b : FormIdx n p q, g3 b w := by
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [g3, ψ₃]; ring
    dsimp only [g_rhs]; rw [hs1, hs2]
  have hT_neg : ∀ f : C87.ChartSpace n → ℂ, SliceCCInfOnHalfSpace f →
      T_tan r δ m χtd (fun w => -(f w)) y = -T_tan r δ m χtd f y := by
    intro f hf
    dsimp only [T_tan]
    have h1 : (fun w => (χtd w : ℂ) * -(f w)) = fun w => (-1 : ℂ) * ((χtd w : ℂ) * f w) := by
      funext w; ring
    rw [h1, tanBesselL2_const_mul_halfSpace r δ m hδ hm0 (-1 : ℂ) (sliceCCInf_mul_contDiff hχC_cd hf) hy]
    ring
  have hη1_T : ∀ f : C87.ChartSpace n → ℂ, (η₁ y : ℂ) * T_tan r δ m χtd f y = T_tan r δ m χtd f y := by
    intro f
    by_cases hyts : y ∈ tsupport χtd
    · rw [hη₁_ts y hyts, Complex.ofReal_one, one_mul]
    · have hχ0 : χtd y = 0 := image_eq_zero_of_notMem_tsupport hyts
      simp [T_tan, hχ0]
  have hPart2 : T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
        C83.W9.tildeCoeff sys (classicalDir S k Φ) a.1 a.2 w) y =
      (∑ μ : Fin (2 * n), T_tan r δ m χtd (fun w => b_coeff μ w * C87.partialChart μ (G_tot a) w) y) -
      (∑ μ : Fin (2 * n), (η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₂ μ w * G_Φ a w) y) -
      (∑ b : FormIdx n p q, (η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₃ b w * G_Φ b w) y) := by
    have hcong : T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
          C83.W9.tildeCoeff sys (classicalDir S k Φ) a.1 a.2 w) y = T_tan r δ m χtd g_rhs y := by
      dsimp only [T_tan]
      rw [tanBesselL2_eq_of_eqOn_halfSpace r δ m hδ hm0 (sliceCCInf_mul_contDiff hχC_cd hg_rhs_sl)
        (fun w hw => by rw [hΦ_pw w hw]) hy]
    rw [hcong]
    have hsplit1 := T_tan_add_halfSpace r δ m hδ hm0 χtd hχtd_cd
      (sliceCCInf_add (sliceCCInf_sum Finset.univ g1 fun μ _ => hg1_sl μ)
        (sliceCCInf_sum Finset.univ g2 fun μ _ => hg2_sl μ))
      (sliceCCInf_sum Finset.univ g3 fun b _ => hg3_sl b) hy
    have hsplit2 := T_tan_add_halfSpace r δ m hδ hm0 χtd hχtd_cd
      (sliceCCInf_sum Finset.univ g1 fun μ _ => hg1_sl μ)
      (sliceCCInf_sum Finset.univ g2 fun μ _ => hg2_sl μ) hy
    have hs1 := T_tan_sum_halfSpace r δ m hδ hm0 χtd hχtd_cd Finset.univ g1 (fun μ _ => hg1_sl μ) hy
    have hs2 := T_tan_sum_halfSpace r δ m hδ hm0 χtd hχtd_cd Finset.univ g2 (fun μ _ => hg2_sl μ) hy
    have hs3 := T_tan_sum_halfSpace r δ m hδ hm0 χtd hχtd_cd Finset.univ g3 (fun b _ => hg3_sl b) hy
    change T_tan r δ m χtd (fun w => ((∑ μ, g1 μ w) + ∑ μ, g2 μ w) + ∑ b, g3 b w) y = _
    rw [hsplit1, hsplit2, hs1, hs2, hs3]
    have h2' : (∑ μ : Fin (2 * n), T_tan r δ m χtd (g2 μ) y) =
        -(∑ μ : Fin (2 * n), (η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₂ μ w * G_Φ a w) y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [hη1_T]
      exact hT_neg (fun w => ψ₂ μ w * G_Φ a w)
        (sliceCCInf_of_contDiff_hasCompactSupport
          (((hb_cd_cs μ).1.mul ((hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const)).mul (hGΦ_cd a))
          (((hb_cd_cs μ).2.mul_right).mul_right))
    have h3' : (∑ b : FormIdx n p q, T_tan r δ m χtd (g3 b) y) =
        -(∑ b : FormIdx n p q, (η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₃ b w * G_Φ b w) y) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hη1_T]
      exact hT_neg (fun w => ψ₃ b w * G_Φ b w)
        (sliceCCInf_of_contDiff_hasCompactSupport
          (((hκC_cd.mul (hc_cd_cs b).1).neg).mul (hGΦ_cd b))
          (((hκC_cs.mul_right).neg).mul_right))
    rw [h2', h3']; ring
  -- Subtract Part 2 from Part 1 and split `b * ∂(T_tan) - T_tan(b * ∂)`.
  rw [hPart1, hPart2]
  have hmain : (∑ μ : Fin (2 * n), b_coeff μ y * C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y) -
      (∑ μ : Fin (2 * n), T_tan r δ m χtd (fun w => b_coeff μ w * C87.partialChart μ (G_tot a) w) y) =
      (∑ μ : Fin (2 * n), b_coeff μ y *
        (C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y -
          T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y)) +
      (∑ μ : Fin (2 * n),
        (b_coeff μ y * T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y -
          T_tan r δ m χtd (fun w => b_coeff μ w * C87.partialChart μ (G_tot a) w) y)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => by ring
  linear_combination hmain

/-- Per-`(δ, u, k)` step of `gc_adjoint_commutator_pairing_smooth`, given precomputed smooth
chart coefficients and their uniform-in-`δ` pairing bounds. -/
private lemma gc_adjoint_commutator_pairing_smooth_step {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (_hε0 : 0 < ε) (_hε1 : ε ≤ 1) (m : ℕ)
    (hrp_le : r_prev ≤ (2 * m : ℝ)) (hm0 : r ≤ (2 * m : ℝ)) (hre_le : r_prev + ε ≤ (2 * m : ℝ))
    (hm : r + 2 ≤ (2 * m : ℝ))
    {χtd η₁ κtd_fn κtd_inv : C87.ChartSpace n → ℝ}
    (hχtd_cd : ContDiff ℝ ∞ χtd) (hχtd_cs : HasCompactSupport χtd)
    (hχtd_in : ∀ y ∈ sys.Ψ '' sys.Uc, χtd y = χ (sys.Ψinv y))
    (hχtd_out : ∀ y, y ∉ sys.Ψ '' sys.Uc → χtd y = 0)
    (hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc)
    (hη₁_cd : ContDiff ℝ ∞ η₁) (hη₁_cs : HasCompactSupport η₁)
    (hη₁_sub : tsupport η₁ ⊆ sys.Ψ '' sys.Uc)
    (hη₁_ts : ∀ y ∈ tsupport χtd, η₁ y = 1)
    (hκ_cd : ContDiff ℝ ∞ κtd_fn) (hκ_cs : HasCompactSupport κtd_fn)
    (hκi_cd : ContDiff ℝ ∞ κtd_inv) (hκi_cs : HasCompactSupport κtd_inv)
    (hκ_def : ∀ y ∈ sys.Ψ '' sys.Uc, κtd_fn y = η₁ y * sys.tildeKappa y)
    (hκi_def : ∀ y ∈ sys.Ψ '' sys.Uc, κtd_inv y = η₁ y * (sys.tildeKappa y)⁻¹)
    (hκ_inv_eq : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1)
    (b_coeff : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ)
    (c_coeff : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
    (d_coeff : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ)
    (e_coeff : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
    (ψ₁ : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ)
    (ψ₂ : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ)
    (ψ₃ : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ)
    (hb_def : ∀ k μ w, b_coeff k μ w = open Classical in if w ∈ sys.Ψ '' sys.Uc then
      ((η₁ w * C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv w) (coordVec n k))) : ℂ) else 0)
    (hc_def : ∀ k a b w, c_coeff k a b w = open Classical in if w ∈ sys.Ψ '' sys.Uc then
      -(η₁ w : ℂ) * gc_frameDerivMat sys k a b (sys.Ψinv w) else 0)
    (hd_def : ∀ μ j w, d_coeff μ j w = open Classical in if w ∈ sys.Ψ '' sys.Uc then
      ((η₁ w * (W9KohnNirenberg.cnRealEquiv n
        (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j) : ℂ) else 0)
    (he_def : ∀ μ a c w, e_coeff μ a c w = open Classical in if w ∈ sys.Ψ '' sys.Uc then
      (η₁ w : ℂ) * ∑ j : Fin (2 * n),
        ((W9KohnNirenberg.cnRealEquiv n
          (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j : ℂ) *
          gc_frameDerivMat sys j a c (sys.Ψinv w) else 0)
    (hψ₁_def : ∀ k μ w, ψ₁ k μ w = (κtd_fn w : ℂ) * b_coeff k μ w *
      C87.partialChart μ (fun z => (κtd_inv z : ℂ)) w)
    (hψ₂_def : ∀ k μ w, ψ₂ k μ w = b_coeff k μ w * C87.partialChart μ (fun z => (κtd_fn z : ℂ)) w)
    (hψ₃_def : ∀ k a b w, ψ₃ k a b w = -((κtd_fn w : ℂ) * c_coeff k a b w))
    (hb_cd_cs : ∀ k μ, ContDiff ℝ ∞ (b_coeff k μ) ∧ HasCompactSupport (b_coeff k μ))
    (hc_cd_cs : ∀ k a b, ContDiff ℝ ∞ (c_coeff k a b) ∧ HasCompactSupport (c_coeff k a b))
    (hψ₁_cd_cs : ∀ k μ, ContDiff ℝ ∞ (ψ₁ k μ) ∧ HasCompactSupport (ψ₁ k μ))
    (hψ₂_cd_cs : ∀ k μ, ContDiff ℝ ∞ (ψ₂ k μ) ∧ HasCompactSupport (ψ₂ k μ))
    (hψ₃_cd_cs : ∀ k a b, ContDiff ℝ ∞ (ψ₃ k a b) ∧ HasCompactSupport (ψ₃ k a b))
    (C1_a C1_b C3_a C3_b C5_a C5_b : Fin (2 * n) → Fin (2 * n) → ℝ)
    (C2_1 C2_2 C2_3 C2_4 : Fin (2 * n) → Fin (2 * n) → FormIdx n p q → ℝ)
    (C4_a C4_b C6_a C6_b : Fin (2 * n) → FormIdx n p q → FormIdx n p q → ℝ)
    (hT1_nn : ∀ k μ, 0 ≤ C1_a k μ ∧ 0 ≤ C1_b k μ)
    (hT2_nn : ∀ k μ a, 0 ≤ C2_1 k μ a ∧ 0 ≤ C2_2 k μ a ∧ 0 ≤ C2_3 k μ a ∧ 0 ≤ C2_4 k μ a)
    (hT3_nn : ∀ k μ, 0 ≤ C3_a k μ ∧ 0 ≤ C3_b k μ)
    (hT4_nn : ∀ k a b, 0 ≤ C4_a k a b ∧ 0 ≤ C4_b k a b)
    (hT5_nn : ∀ k μ, 0 ≤ C5_a k μ ∧ 0 ≤ C5_b k μ)
    (hT6_nn : ∀ k a b, 0 ≤ C6_a k a b ∧ 0 ≤ C6_b k a b)
    (hT1_bnd : ∀ k μ {δ : ℝ}, 0 < δ → ∀ {F G_tot G_W : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ContDiff ℝ ∞ G_tot → HasCompactSupport G_tot →
      ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
      (∀ y : C87.ChartSpace n, y.2 < 0 →
        G_tot y = ((κtd_fn y : ℂ) * (χtd y : ℂ)) *
          TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W z) y) →
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ (b_coeff k μ y *
          (C87.partialChart μ (T_tan r δ m χtd G_tot) y -
            T_tan r δ m χtd (C87.partialChart μ G_tot) y)) ∂volume).re| ≤
        C1_a k μ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
          C1_b k μ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W))
    (hT2_bnd : ∀ k μ a {δ : ℝ}, 0 < δ →
      ∀ {F_cur G_tot G_W_a : C87.ChartSpace n → ℂ}
        {F_all : Fin (2 * n) → C87.ChartSpace n → ℂ}
        {G_W_all : FormIdx n p q → C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F_cur → MemLp F_cur 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ContDiff ℝ ∞ G_tot → HasCompactSupport G_tot →
      ContDiff ℝ ∞ G_W_a → HasCompactSupport G_W_a →
      (∀ j, SliceCCInfOnHalfSpace (F_all j) ∧
        MemLp (F_all j) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
      (∀ c, SliceCCInfOnHalfSpace (G_W_all c) ∧
        MemLp (G_W_all c) 2 (volume.restrict (C83.W9.HalfSpaceOpen n))) →
      (∀ y : C87.ChartSpace n, y.2 < 0 →
        G_tot y = ((κtd_fn y : ℂ) * (χtd y : ℂ)) *
          TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W_a z) y) →
      (∀ y : C87.ChartSpace n, y.2 < 0 →
        (χtd y : ℂ) * C87.partialChart μ G_W_a y =
          (∑ j : Fin (2 * n), ((χtd y : ℂ) * d_coeff μ j y) * F_all j y) +
            ∑ c : FormIdx n p q, ((χtd y : ℂ) * e_coeff μ a c y) * G_W_all c y) →
      |(∫ y in C83.W9.HalfSpaceOpen n, F_cur y * starRingEnd ℂ
          (b_coeff k μ y * T_tan r δ m χtd (C87.partialChart μ G_tot) y -
            T_tan r δ m χtd (fun w => b_coeff k μ w * C87.partialChart μ G_tot w) y) ∂volume).re| ≤
        C2_1 k μ a * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F_cur) +
          C2_2 k μ a * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W_a) +
          C2_3 k μ a * ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F_all j)) +
          C2_4 k μ a * ∑ c : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W_all c)))
    (hT3_bnd : ∀ k μ {δ : ℝ}, 0 < δ → ∀ {F G_Φ G_W : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ContDiff ℝ ∞ G_Φ → HasCompactSupport G_Φ →
      ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
      (∀ y : C87.ChartSpace n, y.2 < 0 → G_Φ y = T_tan r δ m χtd G_W y) →
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
          (ψ₁ k μ y * T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * G_Φ w) y) ∂volume).re| ≤
        C3_a k μ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
          C3_b k μ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W))
    (hT4_bnd : ∀ k a b {δ : ℝ}, 0 < δ → ∀ {F G_Φ G_W : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ContDiff ℝ ∞ G_Φ → HasCompactSupport G_Φ →
      ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
      (∀ y : C87.ChartSpace n, y.2 < 0 → G_Φ y = T_tan r δ m χtd G_W y) →
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
          (c_coeff k a b y * T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) * G_Φ w) y) ∂volume).re| ≤
        C4_a k a b * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
          C4_b k a b * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W))
    (hT5_bnd : ∀ k μ {δ : ℝ}, 0 < δ → ∀ {F G_Φ G_W : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ContDiff ℝ ∞ G_Φ → HasCompactSupport G_Φ →
      ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
      (∀ y : C87.ChartSpace n, y.2 < 0 → G_Φ y = T_tan r δ m χtd G_W y) →
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
          ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₂ k μ w * G_Φ w) y) ∂volume).re| ≤
        C5_a k μ * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
          C5_b k μ * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W))
    (hT6_bnd : ∀ k a b {δ : ℝ}, 0 < δ → ∀ {F G_Φ G_W : C87.ChartSpace n → ℂ},
      SliceCCInfOnHalfSpace F → MemLp F 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) →
      ContDiff ℝ ∞ G_Φ → HasCompactSupport G_Φ →
      ContDiff ℝ ∞ G_W → HasCompactSupport G_W →
      (∀ y : C87.ChartSpace n, y.2 < 0 → G_Φ y = T_tan r δ m χtd G_W y) →
      |(∫ y in C83.W9.HalfSpaceOpen n, F y * starRingEnd ℂ
          ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₃ k a b w * G_Φ w) y) ∂volume).re| ≤
        C6_a k a b * normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m F) +
          C6_b k a b * normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m G_W))
    {δ : ℝ} (hδ : 0 < δ) {u : PQForm n p q} (hu : u ∈ SmoothDomQ S p q) (k : Fin (2 * n)) :
    |(S.l2Inner (partialDirWeak S u k)
        (partialDirWeak S (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
            (TangentialBesselOp.locFormTanBessel S sys r δ m χ u)) k -
          CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
            (partialDirWeak S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) k))).re| ≤
      (∑ a : FormIdx n p q,
        ((∑ μ : Fin (2 * n), (C1_a k μ + C1_b k μ + C2_1 k μ a + C2_2 k μ a + C2_3 k μ a +
            C2_4 k μ a + C3_a k μ + C3_b k μ + C5_a k μ + C5_b k μ)) +
          ∑ b : FormIdx n p q, (C4_a k a b + C4_b k a b + C6_a k a b + C6_b k a b))) *
        (tanRegGradEnergy S sys r_prev δ m χ₁ u + commLowerEnergy S sys ε r_prev δ m χ₁ u +
          gradL2NormSq S u) := by
  classical
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  have hη₁C_cd : ContDiff ℝ ∞ (fun z => (η₁ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hη₁_cd
  have hη₁C_cs : HasCompactSupport (fun z => (η₁ z : ℂ)) := hη₁_cs.comp_left Complex.ofReal_zero
  have hκC_cd : ContDiff ℝ ∞ (fun z => (κtd_fn z : ℂ)) := Complex.ofRealCLM.contDiff.comp hκ_cd
  have hκC_cs : HasCompactSupport (fun z => (κtd_fn z : ℂ)) := hκ_cs.comp_left Complex.ofReal_zero
  let Φ := TangentialBesselOp.locFormTanBessel S sys r δ m χ u
  let Φs := CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ Φ
  have hΦ_smQ : Φ ∈ SmoothDomQ S p q :=
    locFormTanBessel_mem_smoothDomQ S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hu
  have hΦs_dpq : Φs ∈ C83.W9.DpqW9 S U p q :=
    CommutatorQ1.tanBesselMetricAdjoint_mem_dpq S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
      hΦ_smQ.1 hq1 hqn fun z hz =>
        (BoundaryCoords.vanishesNormalIntrinsic_iff_vanishesNormalAt hz.1
          (sys.Uc_sub_Nhd (hU_sub hz.2)) (sys.Uc_sub_Vr (hU_sub hz.2)) _).1 (hΦ_smQ.2 z hz.1)
  have hΦs_smQ : Φs ∈ SmoothDomQ S p q := dpqW9_subset_smoothDomQ sys hU_sub hΦs_dpq
  have hΦ_van : ∀ z ∈ S.Ω, z ∉ tsupport χ → Φ z = 0 := fun z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc <;> simp [hx, hχ0]
  have hΦs_van : ∀ z ∈ S.Ω, z ∉ tsupport χ → Φs z = 0 := fun z _ hzK => by
    have hχ0 : χ z = 0 := image_eq_zero_of_notMem_tsupport hzK
    change sys.ofCoeff (PQForm.ofCoeff _) z = 0
    refine ofCoeff_pqForm_eq_zero_at sys _ fun I J => ?_
    by_cases hx : z ∈ sys.Uc <;> simp [hx, hχ0]
  have hu1_sm : C83.W9.SmoothOnClosureW9 S.Ω (fun z => (χ₁ z : ℂ) • u z) :=
    smoothOnClosureW9_smul_real S hχ₁_cd hu.1
  have hu1_van : ∀ z : Cn n, z ∉ tsupport χ₁ → ((χ₁ z : ℂ) • u z) = 0 := fun z hz => by
    simp [image_eq_zero_of_notMem_tsupport hz]
  have hGW_ex := fun b : FormIdx n p q =>
    q1_tildeCoeff_compact_schwartz_lift sys hU_sub hχ₁_cs.isCompact hχ₁_sub hu1_sm hu1_van b.1 b.2
  let G_W : FormIdx n p q → C87.ChartSpace n → ℂ := fun b => (hGW_ex b).choose
  have hGW_cd : ∀ b, ContDiff ℝ ∞ (G_W b) := fun b => (hGW_ex b).choose_spec.1
  have hGW_cs : ∀ b, HasCompactSupport (G_W b) := fun b => (hGW_ex b).choose_spec.2.1
  have hGW_eq : ∀ b (y : C87.ChartSpace n), y.2 ≤ 0 →
      G_W b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) b.1 b.2 y :=
    fun b => (hGW_ex b).choose_spec.2.2
  have hF_ex := fun (j : Fin (2 * n)) (b : FormIdx n p q) =>
    q1_tildeCoeff_compact_schwartz_lift sys hU_sub hχ₁_cs.isCompact hχ₁_sub
      (smoothOnClosureW9_smul_real S hχ₁_cd (smoothOnClosureW9_classicalDir S j hu.1))
      (fun z hz => by simp [image_eq_zero_of_notMem_tsupport hz]) b.1 b.2
  let F : Fin (2 * n) → FormIdx n p q → C87.ChartSpace n → ℂ := fun j b => (hF_ex j b).choose
  have hF_cd : ∀ j b, ContDiff ℝ ∞ (F j b) := fun j b => (hF_ex j b).choose_spec.1
  have hF_cs : ∀ j b, HasCompactSupport (F j b) := fun j b => (hF_ex j b).choose_spec.2.1
  have hF_eq : ∀ j b (y : C87.ChartSpace n), y.2 ≤ 0 →
      F j b y = C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • classicalDir S j u z) b.1 b.2 y :=
    fun j b => (hF_ex j b).choose_spec.2.2
  have hGΦ_ex := fun b : FormIdx n p q =>
    q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0 hχtd_cd hχtd_cs (hGW_cd b) (hGW_cs b)
  let G_Φ : FormIdx n p q → C87.ChartSpace n → ℂ := fun b => (hGΦ_ex b).choose
  have hGΦ_cd : ∀ b, ContDiff ℝ ∞ (G_Φ b) := fun b => (hGΦ_ex b).choose_spec.1
  have hGΦ_cs : ∀ b, HasCompactSupport (G_Φ b) := fun b => (hGΦ_ex b).choose_spec.2.1
  have hGΦ_eq_T : ∀ b (y : C87.ChartSpace n), y.2 < 0 → G_Φ b y = T_tan r δ m χtd (G_W b) y :=
    fun b => (hGΦ_ex b).choose_spec.2.2.1
  let G_tot : FormIdx n p q → C87.ChartSpace n → ℂ := fun b w => (κtd_fn w : ℂ) * G_Φ b w
  have hGt_cd : ∀ b, ContDiff ℝ ∞ (G_tot b) := fun b => hκC_cd.mul (hGΦ_cd b)
  have hGt_cs : ∀ b, HasCompactSupport (G_tot b) := fun b => hκC_cs.mul_right
  have hTG_ex := fun b : FormIdx n p q =>
    q1_T_tan_ccInf_schwartz_lift r δ m hδ hm0 hχtd_cd hχtd_cs (hGt_cd b) (hGt_cs b)
  let T_Gtot : FormIdx n p q → C87.ChartSpace n → ℂ := fun b => (hTG_ex b).choose
  have hTG_cd : ∀ b, ContDiff ℝ ∞ (T_Gtot b) := fun b => (hTG_ex b).choose_spec.1
  have hTG_cs : ∀ b, HasCompactSupport (T_Gtot b) := fun b => (hTG_ex b).choose_spec.2.1
  have hTG_eq : ∀ b (y : C87.ChartSpace n), y.2 < 0 → T_Gtot b y = T_tan r δ m χtd (G_tot b) y :=
    fun b => (hTG_ex b).choose_spec.2.2.1
  have hTG_out : ∀ b y, y ∉ tsupport χtd → T_Gtot b y = 0 :=
    fun b => (hTG_ex b).choose_spec.2.2.2
  have hmatch := q1_tanBessel_chart_coeffs_match sys r δ m hδ hm0 χ χ₁ hχ_eq χtd η₁ κtd_fn κtd_inv
    hχtd_in hχtd_out hχC_cd hχC_cs hχtd_ts_img hη₁_ts hκ_def hκi_def u G_W G_Φ G_tot T_Gtot
    hGW_cd hGW_eq hGΦ_eq_T hGt_cd (fun _ _ _ => rfl) hTG_eq hTG_out
  -- Relate chart `normSqH` sums to the RHS energies.
  have hE_u : ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) ≤
      commLowerEnergy S sys ε r_prev δ m χ₁ u := by
    have h1 := q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p q) (r_prev + ε) δ m hδ hre_le
      (fun b : FormIdx n p q => C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • u z) b.1 b.2) G_W
      (fun b => ⟨sliceCCInf_of_contDiff_hasCompactSupport (hGW_cd b) (hGW_cs b),
        ((hGW_cd b).continuous.memLp_of_hasCompactSupport (hGW_cs b) : MemLp _ 2 volume).restrict _⟩)
      hGW_eq
    have hEq : tanRegEnergy S sys (r_prev + ε) δ m χ₁ u =
        ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) := by
      unfold tanRegEnergy; exact h1
    rw [← hEq]
    unfold commLowerEnergy
    have := tanRegEnergy_nonneg S sys r_prev δ m χ₁ (S.weakDbar u)
    have := tanRegEnergy_nonneg S sys r_prev δ m χ₁ (S.dbarStar u)
    have := Q1Diag_nonneg S u
    unfold tanRegDbarEnergy tanRegDbarStarEnergy
    linarith
  have hE_grad_j : ∀ j : Fin (2 * n),
      ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b)) =
        tanRegEnergy S sys r_prev δ m χ₁ (partialDirWeak S u j) := by
    intro j
    have h1 := q1_tildeCoeff_tanBesselL2_lintegral_eq (Ideg := FormIdx n p q) r_prev δ m hδ hrp_le
      (fun b : FormIdx n p q => C83.W9.tildeCoeff sys (fun z => (χ₁ z : ℂ) • classicalDir S j u z) b.1 b.2) (F j)
      (fun b => ⟨sliceCCInf_of_contDiff_hasCompactSupport (hF_cd j b) (hF_cs j b),
        ((hF_cd j b).continuous.memLp_of_hasCompactSupport (hF_cs j b) : MemLp _ 2 volume).restrict _⟩)
      (hF_eq j)
    have hEq : tanRegEnergy S sys r_prev δ m χ₁ (classicalDir S j u) =
        ∑ b : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b)) := by
      unfold tanRegEnergy; exact h1
    rw [← hEq]
    have hwk := isWeakCoordDeriv_of_smoothOnClosureW9 S j hu.1
    exact gc_tanRegEnergy_congr_ae S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev hδ m hrp_le
      hwk.2.1 (partialDirWeak_memL2 S u j) (partialDirWeak_eq_ae_classicalDir j hu.1).symm
  have hE_grad : ∑ j : Fin (2 * n), ∑ b : FormIdx n p q,
        normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b)) =
      tanRegGradEnergy S sys r_prev δ m χ₁ u := by
    unfold tanRegGradEnergy
    exact Finset.sum_congr rfl fun j _ => hE_grad_j j
  set E := tanRegGradEnergy S sys r_prev δ m χ₁ u + commLowerEnergy S sys ε r_prev δ m χ₁ u +
    gradL2NormSq S u with hE_def
  have hF_le_E : ∀ j b, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b)) ≤ E := by
    intro j b
    have h1 : normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b)) ≤
        ∑ b' : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b')) :=
      Finset.single_le_sum (f := fun b' => normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b')))
        (fun b' _ => normSqH_nonneg _) (Finset.mem_univ b)
    have h2 : ∑ b' : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b')) ≤
        ∑ j' : Fin (2 * n), ∑ b' : FormIdx n p q,
          normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j' b')) :=
      Finset.single_le_sum (f := fun j' => ∑ b' : FormIdx n p q,
          normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j' b')))
        (fun j' _ => Finset.sum_nonneg fun _ _ => normSqH_nonneg _) (Finset.mem_univ j)
    rw [hE_grad] at h2
    have := commLowerEnergy_nonneg S sys ε r_prev δ m χ₁ u
    have := gradL2NormSq_nonneg S u
    linarith
  have hFsum_le_E : ∀ a, ∑ j : Fin (2 * n),
      normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j a)) ≤ E := by
    intro a
    have h1 : ∑ j : Fin (2 * n), normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j a)) ≤
        ∑ j : Fin (2 * n), ∑ b' : FormIdx n p q,
          normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b')) :=
      Finset.sum_le_sum fun j _ =>
        Finset.single_le_sum (f := fun b' => normSqH (TangentialBesselOp.tanBesselL2 r_prev δ m (F j b')))
          (fun b' _ => normSqH_nonneg _) (Finset.mem_univ a)
    rw [hE_grad] at h1
    have := commLowerEnergy_nonneg S sys ε r_prev δ m χ₁ u
    have := gradL2NormSq_nonneg S u
    linarith
  have hGW_le_E : ∀ b, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) ≤ E := by
    intro b
    have h1 : normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) ≤
        ∑ b' : FormIdx n p q, normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b')) :=
      Finset.single_le_sum (f := fun b' => normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b')))
        (fun b' _ => normSqH_nonneg _) (Finset.mem_univ b)
    have := tanRegGradEnergy_nonneg S sys r_prev δ m χ₁ u
    have := gradL2NormSq_nonneg S u
    linarith
  have hGWsum_le_E : ∑ b : FormIdx n p q,
      normSqH (TangentialBesselOp.tanBesselL2 (r_prev + ε) δ m (G_W b)) ≤ E := by
    have := tanRegGradEnergy_nonneg S sys r_prev δ m χ₁ u
    have := gradL2NormSq_nonneg S u
    linarith
  have hl2 := gc_l2Inner_comm_eq_halfSpace_sum S sys hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub hχ_eq
    hχtd_cd hχtd_cs hχtd_in hχtd_out hη₁_ts hκ_cd hκ_cs hκ_def r hδ m hm hu k
    (hF_cd k) (hF_cs k) (hF_eq k)
  rw [hl2, Complex.re_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have hFka_sl := sliceCCInf_of_contDiff_hasCompactSupport (hF_cd k a) (hF_cs k a)
  have hFka_mem : MemLp (F k a) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
    ((hF_cd k a).continuous.memLp_of_hasCompactSupport (hF_cs k a) : MemLp _ 2 volume).restrict _
  have hS1_int : ∀ μ : Fin (2 * n), IntegrableOn (fun y => F k a y * starRingEnd ℂ
      (b_coeff k μ y * (C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y -
        T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y))) (C83.W9.HalfSpaceOpen n) volume := by
    intro μ
    have hH_open : IsOpen ({w : C87.ChartSpace n | w.2 < 0}) := isOpen_lt continuous_snd continuous_const
    have hpc_cd : ContDiff ℝ ∞ (C87.partialChart μ (T_Gtot a)) :=
      ((hTG_cd a).fderiv_right (by simp)).clm_apply contDiff_const
    have hpc_cs : HasCompactSupport (C87.partialChart μ (T_Gtot a)) :=
      HasCompactSupport.of_support_subset_isCompact (hTG_cs a).isCompact fun w hw => by
        by_contra hnot
        exact hw (by simp [C87.partialChart, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])
    have hpc_mem : MemLp (C87.partialChart μ (T_Gtot a)) 2 (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (hpc_cd.continuous.memLp_of_hasCompactSupport hpc_cs : MemLp _ 2 volume).restrict _
    have hpc_ae : C87.partialChart μ (T_Gtot a) =ᵐ[volume.restrict (C83.W9.HalfSpaceOpen n)]
        C87.partialChart μ (T_tan r δ m χtd (G_tot a)) := by
      filter_upwards [ae_restrict_mem (measurableSet_halfSpaceOpen n)] with y hy
      have hev : T_Gtot a =ᶠ[𝓝 y] T_tan r δ m χtd (G_tot a) :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨_, hH_open.mem_nhds hy, hTG_eq a⟩
      simp [C87.partialChart, hev.fderiv_eq]
    have h1_mem := hpc_mem.ae_eq hpc_ae
    have hGt_d_cd : ContDiff ℝ ∞ (C87.partialChart μ (G_tot a)) :=
      ((hGt_cd a).fderiv_right (by simp)).clm_apply contDiff_const
    have hGt_d_cs : HasCompactSupport (C87.partialChart μ (G_tot a)) :=
      HasCompactSupport.of_support_subset_isCompact (hGt_cs a).isCompact fun w hw => by
        by_contra hnot
        exact hw (by simp [C87.partialChart, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])
    have h2_mem := memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
      ((hGt_d_cd.continuous.memLp_of_hasCompactSupport hGt_d_cs : MemLp _ 2 volume).restrict _)
    exact hFka_mem.integrable_mul (memLp_conj (memLp_mul_bounded (hb_cd_cs k μ).1 (hb_cd_cs k μ).2
      (h1_mem.sub h2_mem)))
  have hS2_int : ∀ μ : Fin (2 * n), IntegrableOn (fun y => F k a y * starRingEnd ℂ
      (b_coeff k μ y * T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y -
        T_tan r δ m χtd (fun w => b_coeff k μ w * C87.partialChart μ (G_tot a) w) y))
      (C83.W9.HalfSpaceOpen n) volume := by
    intro μ
    have hGt_d_cd : ContDiff ℝ ∞ (C87.partialChart μ (G_tot a)) :=
      ((hGt_cd a).fderiv_right (by simp)).clm_apply contDiff_const
    have hGt_d_cs : HasCompactSupport (C87.partialChart μ (G_tot a)) :=
      HasCompactSupport.of_support_subset_isCompact (hGt_cs a).isCompact fun w hw => by
        by_contra hnot
        exact hw (by simp [C87.partialChart, (notMem_tsupport_iff_eventuallyEq.mp hnot).fderiv_eq])
    have hGt_d_mem : MemLp (C87.partialChart μ (G_tot a)) 2
        (volume.restrict (C83.W9.HalfSpaceOpen n)) :=
      (hGt_d_cd.continuous.memLp_of_hasCompactSupport hGt_d_cs : MemLp _ 2 volume).restrict _
    exact hFka_mem.integrable_mul (memLp_conj
      ((memLp_mul_bounded (hb_cd_cs k μ).1 (hb_cd_cs k μ).2
        (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs hGt_d_mem)).sub
        (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
          (memLp_mul_bounded (hb_cd_cs k μ).1 (hb_cd_cs k μ).2 hGt_d_mem))))
  have hS3_int : ∀ μ : Fin (2 * n), IntegrableOn (fun y => F k a y * starRingEnd ℂ
      (ψ₁ k μ y * T_tan r δ m χtd (G_tot a) y)) (C83.W9.HalfSpaceOpen n) volume := fun μ =>
    hFka_mem.integrable_mul (memLp_conj (memLp_mul_bounded (hψ₁_cd_cs k μ).1 (hψ₁_cd_cs k μ).2
      (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
        (((hGt_cd a).continuous.memLp_of_hasCompactSupport (hGt_cs a) : MemLp _ 2 volume).restrict _))))
  have hS4_int : ∀ b : FormIdx n p q, IntegrableOn (fun y => F k a y * starRingEnd ℂ
      (c_coeff k a b y * T_tan r δ m χtd (G_tot b) y)) (C83.W9.HalfSpaceOpen n) volume := fun b =>
    hFka_mem.integrable_mul (memLp_conj (memLp_mul_bounded (hc_cd_cs k a b).1 (hc_cd_cs k a b).2
      (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
        (((hGt_cd b).continuous.memLp_of_hasCompactSupport (hGt_cs b) : MemLp _ 2 volume).restrict _))))
  have hS5_int : ∀ μ : Fin (2 * n), IntegrableOn (fun y => F k a y * starRingEnd ℂ
      ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₂ k μ w * G_Φ a w) y))
      (C83.W9.HalfSpaceOpen n) volume := fun μ =>
    hFka_mem.integrable_mul (memLp_conj (memLp_mul_bounded hη₁C_cd hη₁C_cs
      (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
        (memLp_mul_bounded (hψ₂_cd_cs k μ).1 (hψ₂_cd_cs k μ).2
          (((hGΦ_cd a).continuous.memLp_of_hasCompactSupport (hGΦ_cs a) : MemLp _ 2 volume).restrict _)))))
  have hS6_int : ∀ b : FormIdx n p q, IntegrableOn (fun y => F k a y * starRingEnd ℂ
      ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₃ k a b w * G_Φ b w) y))
      (C83.W9.HalfSpaceOpen n) volume := fun b =>
    hFka_mem.integrable_mul (memLp_conj (memLp_mul_bounded hη₁C_cd hη₁C_cs
      (memLp_T_tan r δ m hm0 hδ hχtd_cd hχtd_cs
        (memLp_mul_bounded (hψ₃_cd_cs k a b).1 (hψ₃_cd_cs k a b).2
          (((hGΦ_cd b).continuous.memLp_of_hasCompactSupport (hGΦ_cs b) : MemLp _ 2 volume).restrict _)))))
  have hpw : ∀ y ∈ C83.W9.HalfSpaceOpen n,
      F k a y * starRingEnd ℂ
          ((κtd_fn y : ℂ) * C83.W9.tildeCoeff sys (classicalDir S k Φs) a.1 a.2 y -
            T_tan r δ m χtd (fun w => (κtd_fn w : ℂ) *
              C83.W9.tildeCoeff sys (classicalDir S k Φ) a.1 a.2 w) y) =
        (∑ μ : Fin (2 * n), F k a y * starRingEnd ℂ
          (b_coeff k μ y * (C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y -
            T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y))) +
        (∑ μ : Fin (2 * n), F k a y * starRingEnd ℂ
          (b_coeff k μ y * T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y -
            T_tan r δ m χtd (fun w => b_coeff k μ w * C87.partialChart μ (G_tot a) w) y)) +
        (∑ μ : Fin (2 * n), F k a y * starRingEnd ℂ
          (ψ₁ k μ y * T_tan r δ m χtd (G_tot a) y)) +
        (∑ b : FormIdx n p q, F k a y * starRingEnd ℂ
          (c_coeff k a b y * T_tan r δ m χtd (G_tot b) y)) +
        (∑ μ : Fin (2 * n), F k a y * starRingEnd ℂ
          ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₂ k μ w * G_Φ a w) y)) +
        (∑ b : FormIdx n p q, F k a y * starRingEnd ℂ
          ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₃ k a b w * G_Φ b w) y)) := by
    intro y hy
    have hd := gc_comm_integrand_decomp sys hU_sub hχ_sub hχtd_cd hχtd_cs
      hχtd_in hχtd_out hχtd_ts_img hη₁_cd hη₁_cs hη₁_sub hη₁_ts
      hκ_cd hκ_cs hκi_cd hκi_cs hκ_inv_eq r hδ m hm0
      hΦ_smQ.1 hΦ_van hΦs_smQ.1 hΦs_van hGΦ_cd hGΦ_cs hTG_cd hTG_cs hTG_out
      hmatch.1 hmatch.2 hTG_eq k a hy
    dsimp only at hd
    rw [hd]
    simp only [map_add, map_sum, mul_add, Finset.mul_sum]
    simp_rw [← hb_def k, ← hc_def k a, ← hψ₁_def k, ← hψ₂_def k, ← hψ₃_def k]
    rfl
  rw [setIntegral_congr_fun (measurableSet_halfSpaceOpen n) hpw]
  let I1 : C87.ChartSpace n → ℂ := fun y => ∑ μ : Fin (2 * n), F k a y * starRingEnd ℂ
    (b_coeff k μ y * (C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y -
      T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y))
  let I2 : C87.ChartSpace n → ℂ := fun y => ∑ μ : Fin (2 * n), F k a y * starRingEnd ℂ
    (b_coeff k μ y * T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y -
      T_tan r δ m χtd (fun w => b_coeff k μ w * C87.partialChart μ (G_tot a) w) y)
  let I3 : C87.ChartSpace n → ℂ := fun y => ∑ μ : Fin (2 * n), F k a y * starRingEnd ℂ
    (ψ₁ k μ y * T_tan r δ m χtd (G_tot a) y)
  let I4 : C87.ChartSpace n → ℂ := fun y => ∑ b : FormIdx n p q, F k a y * starRingEnd ℂ
    (c_coeff k a b y * T_tan r δ m χtd (G_tot b) y)
  let I5 : C87.ChartSpace n → ℂ := fun y => ∑ μ : Fin (2 * n), F k a y * starRingEnd ℂ
    ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₂ k μ w * G_Φ a w) y)
  let I6 : C87.ChartSpace n → ℂ := fun y => ∑ b : FormIdx n p q, F k a y * starRingEnd ℂ
    ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₃ k a b w * G_Φ b w) y)
  have hI1 : IntegrableOn I1 (C83.W9.HalfSpaceOpen n) volume :=
    integrable_finsetSum Finset.univ fun μ _ => hS1_int μ
  have hI2 : IntegrableOn I2 (C83.W9.HalfSpaceOpen n) volume :=
    integrable_finsetSum Finset.univ fun μ _ => hS2_int μ
  have hI3 : IntegrableOn I3 (C83.W9.HalfSpaceOpen n) volume :=
    integrable_finsetSum Finset.univ fun μ _ => hS3_int μ
  have hI4 : IntegrableOn I4 (C83.W9.HalfSpaceOpen n) volume :=
    integrable_finsetSum Finset.univ fun b _ => hS4_int b
  have hI5 : IntegrableOn I5 (C83.W9.HalfSpaceOpen n) volume :=
    integrable_finsetSum Finset.univ fun μ _ => hS5_int μ
  have hI6 : IntegrableOn I6 (C83.W9.HalfSpaceOpen n) volume :=
    integrable_finsetSum Finset.univ fun b _ => hS6_int b
  have hI12 : IntegrableOn (fun y => I1 y + I2 y) (C83.W9.HalfSpaceOpen n) volume := hI1.add hI2
  have hI123 : IntegrableOn (fun y => I1 y + I2 y + I3 y) (C83.W9.HalfSpaceOpen n) volume := hI12.add hI3
  have hI1234 : IntegrableOn (fun y => I1 y + I2 y + I3 y + I4 y) (C83.W9.HalfSpaceOpen n) volume := hI123.add hI4
  have hI12345 : IntegrableOn (fun y => I1 y + I2 y + I3 y + I4 y + I5 y) (C83.W9.HalfSpaceOpen n) volume := hI1234.add hI5
  have hsplit : (∫ y in C83.W9.HalfSpaceOpen n,
        I1 y + I2 y + I3 y + I4 y + I5 y + I6 y ∂volume) =
      (∫ y in C83.W9.HalfSpaceOpen n, I1 y ∂volume) +
      (∫ y in C83.W9.HalfSpaceOpen n, I2 y ∂volume) +
      (∫ y in C83.W9.HalfSpaceOpen n, I3 y ∂volume) +
      (∫ y in C83.W9.HalfSpaceOpen n, I4 y ∂volume) +
      (∫ y in C83.W9.HalfSpaceOpen n, I5 y ∂volume) +
      (∫ y in C83.W9.HalfSpaceOpen n, I6 y ∂volume) := by
    rw [integral_add hI12345 hI6, integral_add hI1234 hI5, integral_add hI123 hI4,
      integral_add hI12 hI3, integral_add hI1 hI2]
  change (|(∫ y in C83.W9.HalfSpaceOpen n,
    I1 y + I2 y + I3 y + I4 y + I5 y + I6 y ∂volume).re| ≤ _)
  rw [hsplit]
  dsimp only [I1, I2, I3, I4, I5, I6]
  rw [integral_finsetSum _ fun μ _ => hS1_int μ,
    integral_finsetSum _ fun μ _ => hS2_int μ,
    integral_finsetSum _ fun μ _ => hS3_int μ,
    integral_finsetSum _ fun b _ => hS4_int b,
    integral_finsetSum _ fun μ _ => hS5_int μ,
    integral_finsetSum _ fun b _ => hS6_int b]
  simp only [Complex.add_re, Complex.re_sum]
  have habs6 : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℝ,
      |x₁ + x₂ + x₃ + x₄ + x₅ + x₆| ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := by
    intro x₁ x₂ x₃ x₄ x₅ x₆
    calc |x₁ + x₂ + x₃ + x₄ + x₅ + x₆|
        ≤ |x₁ + x₂ + x₃ + x₄ + x₅| + |x₆| := abs_add_le _ _
      _ ≤ |x₁ + x₂ + x₃ + x₄| + |x₅| + |x₆| := by linarith [abs_add_le (x₁ + x₂ + x₃ + x₄) x₅]
      _ ≤ |x₁ + x₂ + x₃| + |x₄| + |x₅| + |x₆| := by linarith [abs_add_le (x₁ + x₂ + x₃) x₄]
      _ ≤ |x₁ + x₂| + |x₃| + |x₄| + |x₅| + |x₆| := by linarith [abs_add_le (x₁ + x₂) x₃]
      _ ≤ |x₁| + |x₂| + |x₃| + |x₄| + |x₅| + |x₆| := by linarith [abs_add_le x₁ x₂]
  refine (habs6 _ _ _ _ _ _).trans ?_
  have hGt_eq_form : ∀ y : C87.ChartSpace n, y.2 < 0 →
      G_tot a y = ((κtd_fn y : ℂ) * (χtd y : ℂ)) *
        TangentialBesselOp.tanBesselL2 r δ m (fun z => (χtd z : ℂ) * G_W a z) y := fun y hy => by
    dsimp only [G_tot]; rw [hGΦ_eq_T a y hy]; dsimp only [T_tan]; ring
  have hB1 : |∑ μ : Fin (2 * n), (∫ y in C83.W9.HalfSpaceOpen n, F k a y * starRingEnd ℂ
      (b_coeff k μ y * (C87.partialChart μ (T_tan r δ m χtd (G_tot a)) y -
        T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y)) ∂volume).re| ≤
      ∑ μ : Fin (2 * n), (C1_a k μ + C1_b k μ) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    have hb := hT1_bnd k μ hδ hFka_sl hFka_mem (hGt_cd a) (hGt_cs a) (hGW_cd a) (hGW_cs a) hGt_eq_form
    have hle1 := mul_le_mul_of_nonneg_left (hF_le_E k a) (hT1_nn k μ).1
    have hle2 := mul_le_mul_of_nonneg_left (hGW_le_E a) (hT1_nn k μ).2
    linarith
  have hB2 : |∑ μ : Fin (2 * n), (∫ y in C83.W9.HalfSpaceOpen n, F k a y * starRingEnd ℂ
      (b_coeff k μ y * T_tan r δ m χtd (C87.partialChart μ (G_tot a)) y -
        T_tan r δ m χtd (fun w => b_coeff k μ w * C87.partialChart μ (G_tot a) w) y) ∂volume).re| ≤
      ∑ μ : Fin (2 * n), (C2_1 k μ a + C2_2 k μ a + C2_3 k μ a + C2_4 k μ a) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    have hinv_eq : ∀ y : C87.ChartSpace n, y.2 < 0 →
        (χtd y : ℂ) * C87.partialChart μ (G_W a) y =
          (∑ j : Fin (2 * n), ((χtd y : ℂ) * d_coeff μ j y) * F j a y) +
            ∑ c : FormIdx n p q, ((χtd y : ℂ) * e_coeff μ a c y) * G_W c y := fun y hy => by
      have h := gc_chi_mul_partialChart_eq sys hU_sub hχ_sub hχ_eq hχtd_cd
        hχtd_in hχtd_out hη₁_ts hu.1 hGW_eq hF_eq μ a hy
      rw [h]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => by rw [hd_def μ j y]
      · refine Finset.sum_congr rfl fun c _ => by rw [he_def μ a c y]
    have hb := hT2_bnd k μ a hδ hFka_sl hFka_mem (hGt_cd a) (hGt_cs a) (hGW_cd a) (hGW_cs a)
      (fun j => ⟨sliceCCInf_of_contDiff_hasCompactSupport (hF_cd j a) (hF_cs j a),
        ((hF_cd j a).continuous.memLp_of_hasCompactSupport (hF_cs j a) : MemLp _ 2 volume).restrict _⟩)
      (fun c => ⟨sliceCCInf_of_contDiff_hasCompactSupport (hGW_cd c) (hGW_cs c),
        ((hGW_cd c).continuous.memLp_of_hasCompactSupport (hGW_cs c) : MemLp _ 2 volume).restrict _⟩)
      hGt_eq_form hinv_eq
    have hnn := hT2_nn k μ a
    have hle1 := mul_le_mul_of_nonneg_left (hF_le_E k a) hnn.1
    have hle2 := mul_le_mul_of_nonneg_left (hGW_le_E a) hnn.2.1
    have hle3 := mul_le_mul_of_nonneg_left (hFsum_le_E a) hnn.2.2.1
    have hle4 := mul_le_mul_of_nonneg_left hGWsum_le_E hnn.2.2.2
    linarith
  have hB3 : |∑ μ : Fin (2 * n), (∫ y in C83.W9.HalfSpaceOpen n, F k a y * starRingEnd ℂ
      (ψ₁ k μ y * T_tan r δ m χtd (G_tot a) y) ∂volume).re| ≤
      ∑ μ : Fin (2 * n), (C3_a k μ + C3_b k μ) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    have hb := hT3_bnd k μ hδ hFka_sl hFka_mem (hGΦ_cd a) (hGΦ_cs a) (hGW_cd a) (hGW_cs a) (hGΦ_eq_T a)
    have hle1 := mul_le_mul_of_nonneg_left (hF_le_E k a) (hT3_nn k μ).1
    have hle2 := mul_le_mul_of_nonneg_left (hGW_le_E a) (hT3_nn k μ).2
    dsimp only [G_tot]; linarith
  have hB4 : |∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n, F k a y * starRingEnd ℂ
      (c_coeff k a b y * T_tan r δ m χtd (G_tot b) y) ∂volume).re| ≤
      ∑ b : FormIdx n p q, (C4_a k a b + C4_b k a b) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have hb := hT4_bnd k a b hδ hFka_sl hFka_mem (hGΦ_cd b) (hGΦ_cs b) (hGW_cd b) (hGW_cs b) (hGΦ_eq_T b)
    have hle1 := mul_le_mul_of_nonneg_left (hF_le_E k a) (hT4_nn k a b).1
    have hle2 := mul_le_mul_of_nonneg_left (hGW_le_E b) (hT4_nn k a b).2
    dsimp only [G_tot]; linarith
  have hB5 : |∑ μ : Fin (2 * n), (∫ y in C83.W9.HalfSpaceOpen n, F k a y * starRingEnd ℂ
      ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₂ k μ w * G_Φ a w) y) ∂volume).re| ≤
      ∑ μ : Fin (2 * n), (C5_a k μ + C5_b k μ) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
    have hb := hT5_bnd k μ hδ hFka_sl hFka_mem (hGΦ_cd a) (hGΦ_cs a) (hGW_cd a) (hGW_cs a) (hGΦ_eq_T a)
    have hle1 := mul_le_mul_of_nonneg_left (hF_le_E k a) (hT5_nn k μ).1
    have hle2 := mul_le_mul_of_nonneg_left (hGW_le_E a) (hT5_nn k μ).2
    linarith
  have hB6 : |∑ b : FormIdx n p q, (∫ y in C83.W9.HalfSpaceOpen n, F k a y * starRingEnd ℂ
      ((η₁ y : ℂ) * T_tan r δ m χtd (fun w => ψ₃ k a b w * G_Φ b w) y) ∂volume).re| ≤
      ∑ b : FormIdx n p q, (C6_a k a b + C6_b k a b) * E := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    have hb := hT6_bnd k a b hδ hFka_sl hFka_mem (hGΦ_cd b) (hGΦ_cs b) (hGW_cd b) (hGW_cs b) (hGΦ_eq_T b)
    have hle1 := mul_le_mul_of_nonneg_left (hF_le_E k a) (hT6_nn k a b).1
    have hle2 := mul_le_mul_of_nonneg_left (hGW_le_E b) (hT6_nn k a b).2
    linarith
  calc _ ≤ (∑ μ : Fin (2 * n), (C1_a k μ + C1_b k μ) * E) +
        (∑ μ : Fin (2 * n), (C2_1 k μ a + C2_2 k μ a + C2_3 k μ a + C2_4 k μ a) * E) +
        (∑ μ : Fin (2 * n), (C3_a k μ + C3_b k μ) * E) +
        (∑ b : FormIdx n p q, (C4_a k a b + C4_b k a b) * E) +
        (∑ μ : Fin (2 * n), (C5_a k μ + C5_b k μ) * E) +
        (∑ b : FormIdx n p q, (C6_a k a b + C6_b k a b) * E) := by linarith
    _ = _ := by
      simp only [← Finset.sum_mul, ← add_mul]
      congr 1
      simp only [Finset.sum_add_distrib]
      ring

/-- `[∂_{x_k}, T*]` applied to `T u`, tested against `∂_{x_k} u`, for smooth boundary-admissible
`u ∈ SmoothDomQ` (classical derivatives), uniformly in `δ > 0`; see
`gc_adjoint_commutator_pairing` for the mathematics. -/
private theorem gc_adjoint_commutator_pairing_smooth {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (_hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (_hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ u : PQForm n p q, u ∈ SmoothDomQ S p q →
      ∀ k : Fin (2 * n),
      |(S.l2Inner (partialDirWeak S u k)
          (partialDirWeak S (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
              (TangentialBesselOp.locFormTanBessel S sys r δ m χ u)) k -
            CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
              (partialDirWeak S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) k))).re| ≤
        C * (tanRegGradEnergy S sys r_prev δ m χ₁ u + commLowerEnergy S sys ε r_prev δ m χ₁ u +
          gradL2NormSq S u) := by
  classical
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  -- Chart cutoff `χtd`, outer cutoff `η₁`, and density cutoffs `κtd_fn`, `κtd_inv`.
  let χtd : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then χ (sys.Ψinv y) else 0
  obtain ⟨hχtd_cd, hχtd_cs, hχtd_sub_U⟩ := contDiff_cutoff_chart sys hU_sub hχ_cd hχ_cs hχ_sub
  have hχtd_ts_img : tsupport χtd ⊆ sys.Ψ '' sys.Uc :=
    hχtd_sub_U.trans (Set.image_mono hU_sub)
  have hχC_cd : ContDiff ℝ ∞ (fun z => (χtd z : ℂ)) := Complex.ofRealCLM.contDiff.comp hχtd_cd
  have hχC_cs : HasCompactSupport (fun z => (χtd z : ℂ)) := hχtd_cs.comp_left Complex.ofReal_zero
  obtain ⟨η₁, hη₁_cd, hη₁_cs, hη₁_sub, _, hη₁_ts⟩ :=
    Catlin.Standard.Calculus.SmoothUrysohn.exists_cutoff_on_compact
      hχtd_cs.isCompact sys.isOpen_image hχtd_ts_img
  have hη₁C_cd : ContDiff ℝ ∞ (fun z => (η₁ z : ℂ)) := Complex.ofRealCLM.contDiff.comp hη₁_cd
  have hη₁C_cs : HasCompactSupport (fun z => (η₁ z : ℂ)) := hη₁_cs.comp_left Complex.ofReal_zero
  let κtd_fn : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * sys.tildeKappa y else 0
  let κtd_inv : C87.ChartSpace n → ℝ := fun y =>
    if y ∈ sys.Ψ '' sys.Uc then η₁ y * (sys.tildeKappa y)⁻¹ else 0
  have hκ_smooth : ContDiffOn ℝ ∞ sys.tildeKappa (sys.Ψ '' sys.Uc) := sys.contDiffOn_tildeKappa
  have hκi_smooth : ContDiffOn ℝ ∞ (fun y => (sys.tildeKappa y)⁻¹) (sys.Ψ '' sys.Uc) :=
    hκ_smooth.inv fun y hy => (sys.tildeKappa_pos hy).ne'
  have hκ_cd_cs : ContDiff ℝ ∞ κtd_fn ∧ HasCompactSupport κtd_fn :=
    gc_contDiff_zeroExt_mul_cutoff_real sys.isOpen_image hη₁_cd hη₁_cs hη₁_sub hκ_smooth
  have hκi_cd_cs : ContDiff ℝ ∞ κtd_inv ∧ HasCompactSupport κtd_inv :=
    gc_contDiff_zeroExt_mul_cutoff_real sys.isOpen_image hη₁_cd hη₁_cs hη₁_sub hκi_smooth
  have hκ_inv_eq : ∀ y ∈ tsupport χtd, κtd_fn y * κtd_inv y = 1 := fun y hy => by
    have hyUc := hχtd_ts_img hy
    simp only [κtd_fn, κtd_inv, hyUc, ↓reduceIte, hη₁_ts y hy, one_mul]
    exact mul_inv_cancel₀ (sys.tildeKappa_pos hyUc).ne'
  -- Smooth compactly supported chart coefficient functions (independent of δ and u).
  let b_coeff : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ := fun k μ w =>
    if w ∈ sys.Ψ '' sys.Uc then
      ((η₁ w * C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv w) (coordVec n k))) : ℂ) else 0
  let c_coeff : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun k a b w =>
    if w ∈ sys.Ψ '' sys.Uc then -(η₁ w : ℂ) * gc_frameDerivMat sys k a b (sys.Ψinv w) else 0
  let d_coeff : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ := fun μ j w =>
    if w ∈ sys.Ψ '' sys.Uc then
      ((η₁ w * (W9KohnNirenberg.cnRealEquiv n
        (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j) : ℂ) else 0
  let e_coeff : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun μ a c w =>
    if w ∈ sys.Ψ '' sys.Uc then
      (η₁ w : ℂ) * ∑ j : Fin (2 * n),
        ((W9KohnNirenberg.cnRealEquiv n
          (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j : ℂ) *
          gc_frameDerivMat sys j a c (sys.Ψinv w) else 0
  have hb_cd_cs : ∀ k μ, ContDiff ℝ ∞ (b_coeff k μ) ∧ HasCompactSupport (b_coeff k μ) := by
    intro k μ
    have hf : ContDiffOn ℝ ∞ (fun w =>
        (C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv w) (coordVec n k)) : ℂ)) (sys.Ψ '' sys.Uc) := by
      have hfd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ sys.Ψ z (coordVec n k)) sys.Uc :=
        (sys.smooth_Ψ.fderiv_of_isOpen sys.isOpen_Uc (by simp)).clm_apply contDiffOn_const
      exact Complex.ofRealCLM.contDiff.comp_contDiffOn
        ((C87.chartCoordCLM n μ).contDiff.comp_contDiffOn
          (hfd.comp sys.smooth_Ψinv sys.mapsTo_Ψinv))
    have h := gc_contDiff_zeroExt_mul_cutoff sys.isOpen_image hη₁_cd hη₁_cs hη₁_sub hf
    have heq : b_coeff k μ = fun w => if w ∈ sys.Ψ '' sys.Uc then
        (η₁ w : ℂ) * (C87.chartCoordCLM n μ (fderiv ℝ sys.Ψ (sys.Ψinv w) (coordVec n k)) : ℂ) else 0 := by
      funext w; by_cases hw : w ∈ sys.Ψ '' sys.Uc <;> simp only [b_coeff, hw, ↓reduceIte]
    rwa [heq]
  have hc_cd_cs : ∀ k a b, ContDiff ℝ ∞ (c_coeff k a b) ∧ HasCompactSupport (c_coeff k a b) := by
    intro k a b
    have hf : ContDiffOn ℝ ∞ (fun w => -gc_frameDerivMat sys k a b (sys.Ψinv w)) (sys.Ψ '' sys.Uc) :=
      ((gc_contDiffOn_frameDerivMat sys k a b).comp sys.smooth_Ψinv sys.mapsTo_Ψinv).neg
    have h := gc_contDiff_zeroExt_mul_cutoff sys.isOpen_image hη₁_cd hη₁_cs hη₁_sub hf
    have heq : c_coeff k a b = fun w => if w ∈ sys.Ψ '' sys.Uc then
        (η₁ w : ℂ) * (-gc_frameDerivMat sys k a b (sys.Ψinv w)) else 0 := by
      funext w; by_cases hw : w ∈ sys.Ψ '' sys.Uc <;> simp only [c_coeff, hw, ↓reduceIte, neg_mul, mul_neg]
    rwa [heq]
  have hd_cd_cs : ∀ μ j, ContDiff ℝ ∞ (d_coeff μ j) ∧ HasCompactSupport (d_coeff μ j) := by
    intro μ j
    have hf : ContDiffOn ℝ ∞ (fun w =>
        ((W9KohnNirenberg.cnRealEquiv n (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j : ℂ))
        (sys.Ψ '' sys.Uc) := by
      have hfd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ)) (sys.Ψ '' sys.Uc) :=
        (sys.smooth_Ψinv.fderiv_of_isOpen sys.isOpen_image (by simp)).clm_apply contDiffOn_const
      have hproj : ContDiff ℝ ∞ (fun x : Cn n => ((W9KohnNirenberg.cnRealEquiv n x).ofLp j : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ).contDiff.comp
            (W9KohnNirenberg.cnRealEquiv n).toContinuousLinearEquiv.contDiff)
      exact hproj.comp_contDiffOn hfd
    have h := gc_contDiff_zeroExt_mul_cutoff sys.isOpen_image hη₁_cd hη₁_cs hη₁_sub hf
    have heq : d_coeff μ j = fun w => if w ∈ sys.Ψ '' sys.Uc then
        (η₁ w : ℂ) * ((W9KohnNirenberg.cnRealEquiv n
          (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j : ℂ) else 0 := by
      funext w; by_cases hw : w ∈ sys.Ψ '' sys.Uc <;> simp only [d_coeff, hw, ↓reduceIte]
    rwa [heq]
  have he_cd_cs : ∀ μ a c, ContDiff ℝ ∞ (e_coeff μ a c) ∧ HasCompactSupport (e_coeff μ a c) := by
    intro μ a c
    have hf : ContDiffOn ℝ ∞ (fun w => ∑ j : Fin (2 * n),
        ((W9KohnNirenberg.cnRealEquiv n (fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ))).ofLp j : ℂ) *
          gc_frameDerivMat sys j a c (sys.Ψinv w)) (sys.Ψ '' sys.Uc) := by
      refine ContDiffOn.sum fun j _ => ?_
      have hfd : ContDiffOn ℝ ∞ (fun w => fderiv ℝ sys.Ψinv w (C87.chartBasisVec n μ)) (sys.Ψ '' sys.Uc) :=
        (sys.smooth_Ψinv.fderiv_of_isOpen sys.isOpen_image (by simp)).clm_apply contDiffOn_const
      have hproj : ContDiff ℝ ∞ (fun x : Cn n => ((W9KohnNirenberg.cnRealEquiv n x).ofLp j : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp
          ((EuclideanSpace.proj j : EuclideanSpace ℝ (Fin (2 * n)) →L[ℝ] ℝ).contDiff.comp
            (W9KohnNirenberg.cnRealEquiv n).toContinuousLinearEquiv.contDiff)
      exact (hproj.comp_contDiffOn hfd).mul
        ((gc_contDiffOn_frameDerivMat sys j a c).comp sys.smooth_Ψinv sys.mapsTo_Ψinv)
    exact gc_contDiff_zeroExt_mul_cutoff sys.isOpen_image hη₁_cd hη₁_cs hη₁_sub hf
  let κtdC : C87.ChartSpace n → ℂ := fun w => (κtd_fn w : ℂ)
  let κtdiC : C87.ChartSpace n → ℂ := fun w => (κtd_inv w : ℂ)
  have hκC_cd : ContDiff ℝ ∞ κtdC := Complex.ofRealCLM.contDiff.comp hκ_cd_cs.1
  have hκC_cs : HasCompactSupport κtdC := hκ_cd_cs.2.comp_left Complex.ofReal_zero
  have hκiC_cd : ContDiff ℝ ∞ κtdiC := Complex.ofRealCLM.contDiff.comp hκi_cd_cs.1
  let ψ₁ : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ := fun k μ w =>
    κtdC w * b_coeff k μ w * C87.partialChart μ κtdiC w
  let ψ₂ : Fin (2 * n) → Fin (2 * n) → C87.ChartSpace n → ℂ := fun k μ w =>
    b_coeff k μ w * C87.partialChart μ κtdC w
  let ψ₃ : Fin (2 * n) → FormIdx n p q → FormIdx n p q → C87.ChartSpace n → ℂ := fun k a b w =>
    -(κtdC w * c_coeff k a b w)
  have hψ₁_cd_cs : ∀ k μ, ContDiff ℝ ∞ (ψ₁ k μ) ∧ HasCompactSupport (ψ₁ k μ) := fun k μ =>
    ⟨(hκC_cd.mul (hb_cd_cs k μ).1).mul ((hκiC_cd.fderiv_right (by simp)).clm_apply contDiff_const),
      (hκC_cs.mul_right).mul_right⟩
  have hψ₂_cd_cs : ∀ k μ, ContDiff ℝ ∞ (ψ₂ k μ) ∧ HasCompactSupport (ψ₂ k μ) := fun k μ =>
    ⟨(hb_cd_cs k μ).1.mul ((hκC_cd.fderiv_right (by simp)).clm_apply contDiff_const),
      (hb_cd_cs k μ).2.mul_right⟩
  have hψ₃_cd_cs : ∀ k a b, ContDiff ℝ ∞ (ψ₃ k a b) ∧ HasCompactSupport (ψ₃ k a b) := fun k a b =>
    ⟨(hκC_cd.mul (hc_cd_cs k a b).1).neg, (hκC_cs.mul_right).neg⟩
  -- Extract uniform-in-δ constants for each of the 6 term families across all finite indices.
  have hT1 := fun k μ => pairing_partialChart_comm_Gtot_le r_prev r ε m hrp_le hre_le hr_lo hr_hi
    χtd κtd_fn hχtd_cd hχtd_cs hκ_cd_cs.1 hκ_cd_cs.2 μ (b_coeff k μ)
    (hb_cd_cs k μ).1 (hb_cd_cs k μ).2
  have hT2 := fun k μ a => gc_pairing_comm_partialChart_Gtot_le r_prev r ε m hrp_le hre_le hr_lo hr_hi
    hε0 hε1 χtd κtd_fn hχtd_cd hχtd_cs hκ_cd_cs.1 hκ_cd_cs.2 μ (b_coeff k μ)
    (hb_cd_cs k μ).1 (hb_cd_cs k μ).2 (d_coeff μ) (fun j => (hd_cd_cs μ j).1)
    (fun j => (hd_cd_cs μ j).2) (e_coeff μ a) (fun c => (he_cd_cs μ a c).1)
    (fun c => (he_cd_cs μ a c).2)
  have hT3 := fun k μ => gc_pairing_zeroOrder_T_tan_le r_prev r ε m hrp_le hre_le hr_lo hr_hi
    χtd hχtd_cd hχtd_cs (ψ₁ k μ) κtdC (hψ₁_cd_cs k μ).1 (hψ₁_cd_cs k μ).2 hκC_cd hκC_cs
  have hT4 := fun k a b => gc_pairing_zeroOrder_T_tan_le r_prev r ε m hrp_le hre_le hr_lo hr_hi
    χtd hχtd_cd hχtd_cs (c_coeff k a b) κtdC (hc_cd_cs k a b).1 (hc_cd_cs k a b).2 hκC_cd hκC_cs
  have hT5 := fun k μ => gc_pairing_zeroOrder_T_tan_le r_prev r ε m hrp_le hre_le hr_lo hr_hi
    χtd hχtd_cd hχtd_cs (fun w => (η₁ w : ℂ)) (ψ₂ k μ) hη₁C_cd hη₁C_cs
    (hψ₂_cd_cs k μ).1 (hψ₂_cd_cs k μ).2
  have hT6 := fun k a b => gc_pairing_zeroOrder_T_tan_le r_prev r ε m hrp_le hre_le hr_lo hr_hi
    χtd hχtd_cd hχtd_cs (fun w => (η₁ w : ℂ)) (ψ₃ k a b) hη₁C_cd hη₁C_cs
    (hψ₃_cd_cs k a b).1 (hψ₃_cd_cs k a b).2
  -- Aggregate finite sums of constants into a single uniform constant `C > 0`.
  let C1_a : Fin (2 * n) → Fin (2 * n) → ℝ := fun k μ => (hT1 k μ).choose
  let C1_b : Fin (2 * n) → Fin (2 * n) → ℝ := fun k μ => (hT1 k μ).choose_spec.choose
  let C2_1 : Fin (2 * n) → Fin (2 * n) → FormIdx n p q → ℝ := fun k μ a => (hT2 k μ a).choose
  let C2_2 : Fin (2 * n) → Fin (2 * n) → FormIdx n p q → ℝ := fun k μ a => (hT2 k μ a).choose_spec.choose
  let C2_3 : Fin (2 * n) → Fin (2 * n) → FormIdx n p q → ℝ := fun k μ a =>
    (hT2 k μ a).choose_spec.choose_spec.choose
  let C2_4 : Fin (2 * n) → Fin (2 * n) → FormIdx n p q → ℝ := fun k μ a =>
    (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose
  let C3_a : Fin (2 * n) → Fin (2 * n) → ℝ := fun k μ => (hT3 k μ).choose
  let C3_b : Fin (2 * n) → Fin (2 * n) → ℝ := fun k μ => (hT3 k μ).choose_spec.choose
  let C4_a : Fin (2 * n) → FormIdx n p q → FormIdx n p q → ℝ := fun k a b => (hT4 k a b).choose
  let C4_b : Fin (2 * n) → FormIdx n p q → FormIdx n p q → ℝ := fun k a b => (hT4 k a b).choose_spec.choose
  let C5_a : Fin (2 * n) → Fin (2 * n) → ℝ := fun k μ => (hT5 k μ).choose
  let C5_b : Fin (2 * n) → Fin (2 * n) → ℝ := fun k μ => (hT5 k μ).choose_spec.choose
  let C6_a : Fin (2 * n) → FormIdx n p q → FormIdx n p q → ℝ := fun k a b => (hT6 k a b).choose
  let C6_b : Fin (2 * n) → FormIdx n p q → FormIdx n p q → ℝ := fun k a b => (hT6 k a b).choose_spec.choose
  let C_tot : ℝ := 1 +
    ∑ k : Fin (2 * n), ∑ a : FormIdx n p q,
      ((∑ μ : Fin (2 * n), (C1_a k μ + C1_b k μ + C2_1 k μ a + C2_2 k μ a + C2_3 k μ a +
          C2_4 k μ a + C3_a k μ + C3_b k μ + C5_a k μ + C5_b k μ)) +
        ∑ b : FormIdx n p q, (C4_a k a b + C4_b k a b + C6_a k a b + C6_b k a b))
  have hC_pos : 0 < C_tot := by
    have hnn : ∀ k μ a b, 0 ≤ C1_a k μ ∧ 0 ≤ C1_b k μ ∧ 0 ≤ C2_1 k μ a ∧ 0 ≤ C2_2 k μ a ∧
        0 ≤ C2_3 k μ a ∧ 0 ≤ C2_4 k μ a ∧ 0 ≤ C3_a k μ ∧ 0 ≤ C3_b k μ ∧ 0 ≤ C4_a k a b ∧
        0 ≤ C4_b k a b ∧ 0 ≤ C5_a k μ ∧ 0 ≤ C5_b k μ ∧ 0 ≤ C6_a k a b ∧ 0 ≤ C6_b k a b :=
      fun k μ a b => ⟨(hT1 k μ).choose_spec.choose_spec.1, (hT1 k μ).choose_spec.choose_spec.2.1,
        (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.1,
        (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.2.1,
        (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
        (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1,
        (hT3 k μ).choose_spec.choose_spec.1, (hT3 k μ).choose_spec.choose_spec.2.1,
        (hT4 k a b).choose_spec.choose_spec.1, (hT4 k a b).choose_spec.choose_spec.2.1,
        (hT5 k μ).choose_spec.choose_spec.1, (hT5 k μ).choose_spec.choose_spec.2.1,
        (hT6 k a b).choose_spec.choose_spec.1, (hT6 k a b).choose_spec.choose_spec.2.1⟩
    have hsum_nn : 0 ≤ ∑ k : Fin (2 * n), ∑ a : FormIdx n p q,
        ((∑ μ : Fin (2 * n), (C1_a k μ + C1_b k μ + C2_1 k μ a + C2_2 k μ a + C2_3 k μ a +
            C2_4 k μ a + C3_a k μ + C3_b k μ + C5_a k μ + C5_b k μ)) +
          ∑ b : FormIdx n p q, (C4_a k a b + C4_b k a b + C6_a k a b + C6_b k a b)) := by
      refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun a _ => add_nonneg ?_ ?_
      · refine Finset.sum_nonneg fun μ _ => ?_
        have h := hnn k μ a a
        linarith
      · refine Finset.sum_nonneg fun b _ => ?_
        have h := hnn k ⟨0, by have := S.hn; omega⟩ a b
        linarith
    dsimp only [C_tot]; linarith
  refine ⟨C_tot, hC_pos, fun {δ} hδ u hu k => ?_⟩
  have hstep := gc_adjoint_commutator_pairing_smooth_step S sys hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 m hrp_le hm0 hre_le hm
    hχtd_cd hχtd_cs (fun y hy => by simp only [hy, ↓reduceIte])
    (fun y hy => by simp only [hy, ↓reduceIte]) hχtd_ts_img
    hη₁_cd hη₁_cs hη₁_sub hη₁_ts hκ_cd_cs.1 hκ_cd_cs.2 hκi_cd_cs.1 hκi_cd_cs.2
    (fun y hy => by simp only [κtd_fn, hy, ↓reduceIte])
    (fun y hy => by simp only [κtd_inv, hy, ↓reduceIte]) hκ_inv_eq
    b_coeff c_coeff d_coeff e_coeff ψ₁ ψ₂ ψ₃
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    hb_cd_cs hc_cd_cs hψ₁_cd_cs hψ₂_cd_cs hψ₃_cd_cs
    C1_a C1_b C3_a C3_b C5_a C5_b C2_1 C2_2 C2_3 C2_4 C4_a C4_b C6_a C6_b
    (fun k μ => ⟨(hT1 k μ).choose_spec.choose_spec.1, (hT1 k μ).choose_spec.choose_spec.2.1⟩)
    (fun k μ a => ⟨(hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.1,
      (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.2.1,
      (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1,
      (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1⟩)
    (fun k μ => ⟨(hT3 k μ).choose_spec.choose_spec.1, (hT3 k μ).choose_spec.choose_spec.2.1⟩)
    (fun k a b => ⟨(hT4 k a b).choose_spec.choose_spec.1, (hT4 k a b).choose_spec.choose_spec.2.1⟩)
    (fun k μ => ⟨(hT5 k μ).choose_spec.choose_spec.1, (hT5 k μ).choose_spec.choose_spec.2.1⟩)
    (fun k a b => ⟨(hT6 k a b).choose_spec.choose_spec.1, (hT6 k a b).choose_spec.choose_spec.2.1⟩)
    (fun k μ => (hT1 k μ).choose_spec.choose_spec.2.2)
    (fun k μ a => (hT2 k μ a).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2)
    (fun k μ => (hT3 k μ).choose_spec.choose_spec.2.2)
    (fun k a b => (hT4 k a b).choose_spec.choose_spec.2.2)
    (fun k μ => (hT5 k μ).choose_spec.choose_spec.2.2)
    (fun k a b => (hT6 k a b).choose_spec.choose_spec.2.2)
    hδ hu k
  have hE0 : 0 ≤ tanRegGradEnergy S sys r_prev δ m χ₁ u +
      commLowerEnergy S sys ε r_prev δ m χ₁ u + gradL2NormSq S u := by
    have := tanRegGradEnergy_nonneg S sys r_prev δ m χ₁ u
    have := commLowerEnergy_nonneg S sys ε r_prev δ m χ₁ u
    have := gradL2NormSq_nonneg S u
    linarith
  refine hstep.trans (mul_le_mul_of_nonneg_right ?_ hE0)
  have hle_k : (∑ a : FormIdx n p q,
        ((∑ μ : Fin (2 * n), (C1_a k μ + C1_b k μ + C2_1 k μ a + C2_2 k μ a + C2_3 k μ a +
            C2_4 k μ a + C3_a k μ + C3_b k μ + C5_a k μ + C5_b k μ)) +
          ∑ b : FormIdx n p q, (C4_a k a b + C4_b k a b + C6_a k a b + C6_b k a b))) ≤
      ∑ k' : Fin (2 * n), ∑ a : FormIdx n p q,
        ((∑ μ : Fin (2 * n), (C1_a k' μ + C1_b k' μ + C2_1 k' μ a + C2_2 k' μ a + C2_3 k' μ a +
            C2_4 k' μ a + C3_a k' μ + C3_b k' μ + C5_a k' μ + C5_b k' μ)) +
          ∑ b : FormIdx n p q, (C4_a k' a b + C4_b k' a b + C6_a k' a b + C6_b k' a b)) := by
    refine Finset.single_le_sum (f := fun k' => ∑ a : FormIdx n p q,
        ((∑ μ : Fin (2 * n), (C1_a k' μ + C1_b k' μ + C2_1 k' μ a + C2_2 k' μ a + C2_3 k' μ a +
            C2_4 k' μ a + C3_a k' μ + C3_b k' μ + C5_a k' μ + C5_b k' μ)) +
          ∑ b : FormIdx n p q, (C4_a k' a b + C4_b k' a b + C6_a k' a b + C6_b k' a b)))
      (fun k' _ => Finset.sum_nonneg fun a _ => add_nonneg ?_ ?_) (Finset.mem_univ k)
    · refine Finset.sum_nonneg fun μ _ => ?_
      have h1 := (hT1 k' μ).choose_spec.choose_spec
      have h2 := (hT2 k' μ a).choose_spec.choose_spec.choose_spec.choose_spec
      have h3 := (hT3 k' μ).choose_spec.choose_spec
      have h5 := (hT5 k' μ).choose_spec.choose_spec
      dsimp only [C1_a, C1_b, C2_1, C2_2, C2_3, C2_4, C3_a, C3_b, C5_a, C5_b]
      linarith [h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h5.1, h5.2.1]
    · refine Finset.sum_nonneg fun b _ => ?_
      have h4 := (hT4 k' a b).choose_spec.choose_spec
      have h6 := (hT6 k' a b).choose_spec.choose_spec
      dsimp only [C4_a, C4_b, C6_a, C6_b]
      linarith [h4.1, h4.2.1, h6.1, h6.2.1]
  dsimp only [C_tot]; linarith
end GradClosureSmoothPairing

/-- `[∂_{x_k}, T*]` applied to `T u`, tested against `∂_{x_k} u`, uniformly in `δ > 0`:
`|Re ⟨∂_k u, ∂_k(T* T u) - T*(∂_k T u)⟩| ≤ C (tanRegGradEnergy r_prev χ₁ u + commLowerEnergy u + ‖∇u‖²)`.
The commutator `[∂_k, T*]` consists of cutoff/density/frame derivative terms of tangential order `r`
and `(χ/κ)[b, Λ^r_δ] ∂_y (κχ ·)` of tangential order `r - 1`; applied to `T u` they are of order
`2r` resp. `2r - 1` on `u`, and are split as `Λ^{r - ε/2}` on `∇u` (order `≤ r_prev`) against
`Λ^{r + ε/2}` on `u` (order `≤ r_prev + ε`), resp. `Λ^{r - 1/2}` on both sides. -/
private theorem gc_adjoint_commutator_pairing {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ u : PQForm n p q, InSmoothH1Closure S p q u →
      ∀ k : Fin (2 * n),
      |(S.l2Inner (partialDirWeak S u k)
          (partialDirWeak S (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
              (TangentialBesselOp.locFormTanBessel S sys r δ m χ u)) k -
            CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
              (partialDirWeak S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) k))).re| ≤
        C * (tanRegGradEnergy S sys r_prev δ m χ₁ u + commLowerEnergy S sys ε r_prev δ m χ₁ u +
          gradL2NormSq S u) := by
  obtain ⟨C, hC, hsm⟩ := gc_adjoint_commutator_pairing_smooth S sys hp hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  refine ⟨C, hC, ?_⟩
  intro δ hδ u hu k
  obtain ⟨φ, hφ, hlim⟩ := hu.2.2
  have hrp_le : r_prev ≤ (2 * m : ℝ) := by linarith
  have hre_le : r_prev + ε ≤ (2 * m : ℝ) := by linarith
  have hφc : ∀ j, InSmoothH1Closure S p q (φ j) := fun j =>
    inSmoothH1Closure_of_smoothDomQ S hp hq1 hqn (hφ j)
  have hTφc : ∀ j, InSmoothH1Closure S p q
      (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ j)) := fun j =>
    locFormTanBessel_inSmoothH1Closure S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
      (hφc j)
  have hTu : InSmoothH1Closure S p q (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) :=
    locFormTanBessel_inSmoothH1Closure S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hu
  have hTsTφc : ∀ j, InSmoothH1Closure S p q (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
      (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ j))) := fun j =>
    tanBesselMetricAdjoint_inSmoothH1Closure S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m
      hm (hTφc j)
  have hTsTu : InSmoothH1Closure S p q (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
      (TangentialBesselOp.locFormTanBessel S sys r δ m χ u)) :=
    tanBesselMetricAdjoint_inSmoothH1Closure S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m
      hm hTu
  have hlimT := gc_locFormTanBessel_graph_tendsto S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs hχ_sub
    r hδ m hm hφc hu hlim
  have hlimTsT := gc_tanBesselMetricAdjoint_graph_tendsto S sys hp hq1 hqn hU hU_sub hχ_cd hχ_cs
    hχ_sub r hδ m hm hTφc hTu hlimT
  -- left-hand side converges
  have hpk := fun k => gc_partial_tendsto (fun j => (hφc j).2.1) hu.2.1 hlim k
  have hD := gc_partial_tendsto (fun j => (hTφc j).2.1) hTu.2.1 hlimT k
  have hG := gc_partial_tendsto (fun j => (hTsTφc j).2.1) hTsTu.2.1 hlimTsT k
  have hTsD := gc_tanBesselMetricAdjoint_l2_tendsto S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm
    (fun j => partialDirWeak_memL2 S _ k) (partialDirWeak_memL2 S _ k) hD
  have hTsD_l2 := fun j => gc_tanBesselMetricAdjoint_memL2Form S sys hU hU_sub hχ_cd hχ_cs hχ_sub
    r hδ m hm (partialDirWeak_memL2 S (TangentialBesselOp.locFormTanBessel S sys r δ m χ (φ j)) k)
  have hTsD0_l2 := gc_tanBesselMetricAdjoint_memL2Form S sys hU hU_sub hχ_cd hχ_cs hχ_sub
    r hδ m hm (partialDirWeak_memL2 S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) k)
  have hz := gc_tendsto_sub (fun j => partialDirWeak_memL2 S _ k) hTsD_l2
    (partialDirWeak_memL2 S _ k) hTsD0_l2 hG hTsD
  have hinner := gc_tendsto_l2Inner (fun j => partialDirWeak_memL2 S (φ j) k)
    (fun j => Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
      (partialDirWeak_memL2 S _ k) (hTsD_l2 j))
    (partialDirWeak_memL2 S u k)
    (Catlin.Standard.DbarTheory.W9Friedrichs.setting_memL2Form_sub
      (partialDirWeak_memL2 S _ k) hTsD0_l2) (hpk k) hz
  have hLHS := ((continuous_abs.comp Complex.continuous_re).tendsto _).comp hinner
  -- right-hand side converges
  obtain ⟨h0, hdb, hds⟩ := gc_domQ_tendsto hq1 (fun j => (hφc j).1) hu.1 hlim
  have hL1 : Filter.Tendsto (fun j => tanRegGradEnergy S sys r_prev δ m χ₁ (φ j)) Filter.atTop
      (𝓝 (tanRegGradEnergy S sys r_prev δ m χ₁ u)) := by
    unfold tanRegGradEnergy
    exact tendsto_finsetSum _ fun k _ => gc_tanRegEnergy_tendsto S sys hU hU_sub hχ₁_cd hχ₁_cs
      hχ₁_sub r_prev hδ m hrp_le (fun j => partialDirWeak_memL2 S _ k)
      (partialDirWeak_memL2 S u k) (hpk k)
  have hl2 := fun j => memL2Form_weakDbar_of_domQ (hφc j).1
  have hl20 := memL2Form_weakDbar_of_domQ hu.1
  have hQ : Filter.Tendsto (fun j => S.Q1Diag (φ j)) Filter.atTop (𝓝 (S.Q1Diag u)) := by
    unfold C83.W9.Setting.Q1Diag C83.W9.Setting.QDiag
    exact ((gc_tendsto_l2NormSq (fun j => (hl2 j).2.1) hl20.2.1 hdb).add
      (gc_tendsto_l2NormSq (fun j => (hl2 j).2.2) hl20.2.2 hds)).add
      (gc_tendsto_l2NormSq (fun j => (hl2 j).1) hl20.1 h0)
  have hL2 : Filter.Tendsto (fun j => commLowerEnergy S sys ε r_prev δ m χ₁ (φ j)) Filter.atTop
      (𝓝 (commLowerEnergy S sys ε r_prev δ m χ₁ u)) := by
    unfold commLowerEnergy tanRegDbarEnergy tanRegDbarStarEnergy
    exact (((gc_tanRegEnergy_tendsto S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub (r_prev + ε) hδ m
      hre_le (fun j => (hl2 j).1) hl20.1 h0).add
      (gc_tanRegEnergy_tendsto S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev hδ m
        hrp_le (fun j => (hl2 j).2.1) hl20.2.1 hdb)).add
      (gc_tanRegEnergy_tendsto S sys hU hU_sub hχ₁_cd hχ₁_cs hχ₁_sub r_prev hδ m
        hrp_le (fun j => (hl2 j).2.2) hl20.2.2 hds)).add hQ
  have hL3 : Filter.Tendsto (fun j => gradL2NormSq S (φ j)) Filter.atTop
      (𝓝 (gradL2NormSq S u)) := by
    unfold gradL2NormSq
    exact tendsto_finsetSum _ fun k _ => gc_tendsto_l2NormSq
      (fun j => partialDirWeak_memL2 S _ k) (partialDirWeak_memL2 S u k) (hpk k)
  have hRHS := ((hL1.add hL2).add hL3).const_mul C
  exact le_of_tendsto_of_tendsto' hLHS hRHS fun j => hsm hδ (φ j) (hφ j) k

end GradClosureHelpers

/-- (K6) Gradient commutator inequality on the smooth-`H¹` closure, uniformly in `δ > 0`:
`‖∇ T u‖² ≤ 2 Re ⟨∇u, ∇ T* T u⟩ + C (tanRegGradEnergy r_prev χ₁ u + commLowerEnergy u + ‖∇u‖²)`.
The order-`2r` cutoff terms are split as `Λ^{r - ε/2}` on `∇u` against `Λ^{r + ε/2}` on `u`. -/
theorem grad_tanBessel_commutator_bound_closure {n p q : ℕ} (S : C83.W9.Setting n)
    (sys : C83.W9.AdmissibleSystem S) (hp : p ≤ n) (hq1 : 1 ≤ q) (hqn : q ≤ n)
    {U : Set (Cn n)} (hU : IsOpen U) (hU_sub : U ⊆ sys.Uc)
    {χ χ₁ : Cn n → ℝ}
    (hχ_cd : ContDiff ℝ ∞ χ) (hχ_cs : HasCompactSupport χ) (hχ_sub : tsupport χ ⊆ U)
    (hχ₁_cd : ContDiff ℝ ∞ χ₁) (hχ₁_cs : HasCompactSupport χ₁) (hχ₁_sub : tsupport χ₁ ⊆ U)
    (hχ_eq : ∀ z ∈ tsupport χ, χ₁ z = 1)
    {ε r_prev r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hrp0 : 0 ≤ r_prev) (hr_lo : r_prev ≤ r) (hr_hi : r ≤ r_prev + ε / 2)
    (m : ℕ) (hm : r + 2 ≤ (2 * m : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → ∀ u : PQForm n p q, InSmoothH1Closure S p q u →
      gradL2NormSq S (TangentialBesselOp.locFormTanBessel S sys r δ m χ u) ≤
        2 * (gradL2Inner S u (CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ
          (TangentialBesselOp.locFormTanBessel S sys r δ m χ u))).re +
          C * (tanRegGradEnergy S sys r_prev δ m χ₁ u + commLowerEnergy S sys ε r_prev δ m χ₁ u +
            gradL2NormSq S u) := by
  obtain ⟨C₄, hC₄, hK4⟩ := partialDirWeak_locFormTanBessel_commutator S sys hp hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  obtain ⟨C₃, hC₃, hP⟩ := gc_adjoint_commutator_pairing S sys hp hq1 hqn hU hU_sub
    hχ_cd hχ_cs hχ_sub hχ₁_cd hχ₁_cs hχ₁_sub hχ_eq hε0 hε1 hrp0 hr_lo hr_hi m hm
  have hm0 : r ≤ (2 * m : ℝ) := by linarith
  refine ⟨(2 * n + 1 : ℝ) * (C₄ + 2 * C₃), by positivity, ?_⟩
  intro δ hδ u hu
  set T := TangentialBesselOp.locFormTanBessel S sys r δ m χ with hT_def
  set Ts := CommutatorQ1.tanBesselMetricAdjoint S sys r δ m χ with hTs_def
  set L := tanRegGradEnergy S sys r_prev δ m χ₁ u + commLowerEnergy S sys ε r_prev δ m χ₁ u +
    gradL2NormSq S u with hL_def
  have hL0 : 0 ≤ L := by
    have := tanRegGradEnergy_nonneg S sys r_prev δ m χ₁ u
    have := commLowerEnergy_nonneg S sys ε r_prev δ m χ₁ u
    have := gradL2NormSq_nonneg S u
    linarith
  -- per-direction inequality
  have hk : ∀ k : Fin (2 * n), S.l2NormSq (partialDirWeak S (T u) k) ≤
      2 * (S.l2Inner (partialDirWeak S u k) (partialDirWeak S (Ts (T u)) k)).re +
        (C₄ + 2 * C₃) * L := by
    intro k
    set a := partialDirWeak S u k with ha_def
    set D := partialDirWeak S (T u) k with hD_def
    set G := partialDirWeak S (Ts (T u)) k with hG_def
    have ha : C83.W9.MemL2Form S a := partialDirWeak_memL2 S u k
    have hD : C83.W9.MemL2Form S D := partialDirWeak_memL2 S (T u) k
    have hG : C83.W9.MemL2Form S G := partialDirWeak_memL2 S (Ts (T u)) k
    have hTa : C83.W9.MemL2Form S (T a) :=
      gc_locFormTanBessel_memL2Form S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm ha
    have hTsD : C83.W9.MemL2Form S (Ts D) :=
      gc_tanBesselMetricAdjoint_memL2Form S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm hD
    have hE : S.l2NormSq (D - T a) ≤ C₄ * L := hK4 hδ u hu k
    have hF : |(S.l2Inner a (G - Ts D)).re| ≤ C₃ * L := hP hδ u hu k
    have hadj : S.l2Inner (T a) D = S.l2Inner a (Ts D) :=
      CommutatorQ1.l2Inner_locFormTanBessel_eq S sys hU hU_sub hχ_cd hχ_cs hχ_sub r hδ m hm0 ha hD
    have hsplit : S.l2Inner a (G - Ts D) = S.l2Inner a G - S.l2Inner a (Ts D) :=
      Catlin.Standard.DbarTheory.W9Friedrichs.setting_l2Inner_sub_right ha hG hTsD
    have hpol := gc_two_re_l2Inner_eq hTa hD
    have hTa0 := S.l2NormSq_nonneg (T a)
    have hFre : -(C₃ * L) ≤ (S.l2Inner a G - S.l2Inner a (Ts D)).re := by
      rw [← hsplit]; exact (abs_le.1 hF).1
    rw [Complex.sub_re, ← hadj] at hFre
    linarith
  -- sum over directions
  have hsum : gradL2NormSq S (T u) ≤
      2 * (gradL2Inner S u (Ts (T u))).re + (2 * n : ℝ) * ((C₄ + 2 * C₃) * L) := by
    unfold gradL2NormSq gradL2Inner
    rw [Complex.re_sum, Finset.mul_sum]
    have hcard : (2 * n : ℝ) * ((C₄ + 2 * C₃) * L) =
        ∑ _k : Fin (2 * n), (C₄ + 2 * C₃) * L := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => hk k
  have hCL : (2 * n : ℝ) * ((C₄ + 2 * C₃) * L) ≤ (2 * n + 1 : ℝ) * (C₄ + 2 * C₃) * L := by
    have : 0 ≤ (C₄ + 2 * C₃) * L := by positivity
    nlinarith
  linarith

end Catlin.Standard.FourierSobolev.KN.RegularizeElliptic

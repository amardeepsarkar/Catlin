import Mathlib
import Catlin.Core.Poly
import Catlin.Core.Wirtinger
import Catlin.Standard.Calculus.Taylor
import Catlin.Standard.Holomorphic.WirtingerChain
import Catlin.Standard.Holomorphic.InverseFunction
import Catlin.Standard.Holomorphic.Leibniz
import Catlin.Standard.Polynomials.PolyIdentity

/-!
# Catlin.Standard.Holomorphic.W4JetComposition

Shared multivariable engine for jets of compositions and formal Wirtinger power-series
substitution (blueprint `found:W4-jet-composition`, Chapter W4 Foundations).

* Analytic jet invariance (`wirtTaylorPoly_comp_eq_of_smoothNear_right`,
  `wirtTaylorPoly_comp_eq_of_smoothNear_left`): for smooth `f, f'` near `0 ∈ ℂⁿ` and smooth
  (in particular holomorphic) `G, G'` near `0 ∈ ℂᵐ` with `G 0 = G' 0 = 0`, `wirtTaylorPoly N (f ∘ G) 0`
  depends only on `wirtTaylorPoly N f 0` and `(wirtTaylorPoly N (fun w => G w k) 0)_{k}`.
* Formal Wirtinger composition (`formalWirtingerSeries`, `formalHolSeries`, `formalConjSeries`,
  `formalPairSubst`, `formalComposeWirtinger`, `polyComposeWirtinger`): coefficientwise
  well-definedness via `MvPowerSeries.HasSubst`, degree-`≤ N` truncation identity via
  `MvPowerSeries.truncTotal_subst`, associativity under formal holomorphic composition
  (`formalComposeWirtinger_comp`), and exact identification
  `formalWirtingerSeries (f ∘ G) 0 = formalComposeWirtinger (formalWirtingerSeries f 0) (formalHolSeries G 0)`
  for smooth `f` near `0` and holomorphic `G` near `0` with `G 0 = 0`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate Topology
open Catlin Catlin.Standard.Calculus

namespace Catlin.Standard.Holomorphic

/-! ## 1. Holomorphicity near a point and smoothness helpers -/

/-- `G` is holomorphic near `w₀`: there exists an open neighbourhood `U` of `w₀` on which `G` is
`ℂ`-differentiable. -/
abbrev HolomorphicNear {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (G : E → F) (w₀ : E) : Prop :=
  ∃ U : Set E, IsOpen U ∧ w₀ ∈ U ∧ DifferentiableOn ℂ G U

theorem HolomorphicNear.smoothNear {m : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {G : Cn m → F} {w₀ : Cn m} (hG : HolomorphicNear G w₀) :
    SmoothNear G w₀ := by
  obtain ⟨U, hU, hw₀, hGU⟩ := hG
  exact ⟨U, hU, hw₀, hGU.contDiffOn_real hU le_rfl⟩

theorem HolomorphicNear.coord {m n : ℕ} {G : Cn m → Cn n} {w₀ : Cn m}
    (hG : HolomorphicNear G w₀) (k : Fin n) :
    HolomorphicNear (fun w => G w k) w₀ := by
  obtain ⟨U, hU, hw₀, hGU⟩ := hG
  refine ⟨U, hU, hw₀, ?_⟩
  exact (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.comp_differentiableOn hGU

theorem SmoothNear.coord {m n : ℕ} {G : Cn m → Cn n} {w₀ : Cn m}
    (hG : SmoothNear G w₀) (k : Fin n) :
    SmoothNear (fun w => G w k) w₀ := by
  obtain ⟨U, hU, hw₀, hGU⟩ := hG
  refine ⟨U, hU, hw₀, ?_⟩
  exact ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).contDiff.comp_contDiffOn hGU

theorem SmoothNear.comp {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : F → H} {G : E → F} {w₀ : E}
    (hf : SmoothNear f (G w₀)) (hG : SmoothNear G w₀) :
    SmoothNear (f ∘ G) w₀ := by
  obtain ⟨UG, hUG, hw₀G, hGU⟩ := hG
  obtain ⟨Uf, hUf, hGw₀, hfU⟩ := hf
  refine ⟨UG ∩ G ⁻¹' Uf, hGU.continuousOn.isOpen_inter_preimage hUG hUf, ⟨hw₀G, hGw₀⟩, ?_⟩
  exact hfU.comp (hGU.mono Set.inter_subset_left) fun _ hx => hx.2

theorem SmoothNear.tendsto_at_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F}
    (hG : SmoothNear G 0) (hG0 : G 0 = 0) :
    Filter.Tendsto G (𝓝 0) (𝓝 0) := by
  have hcont : ContinuousAt G 0 := (SmoothNear.contDiffAt hG).continuousAt
  simpa [hG0] using hcont.tendsto

theorem SmoothNear.isBigO_id_at_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {G : E → F}
    (hG : SmoothNear G 0) (hG0 : G 0 = 0) :
    G =O[𝓝 (0 : E)] (fun w : E => w) := by
  have hdiff : DifferentiableAt ℝ G 0 := (SmoothNear.contDiffAt hG).differentiableAt (by simp)
  simpa [hG0, sub_zero] using hdiff.isBigO_sub

theorem SmoothNear.isBigO_comp_sub_comp {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace F]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : F → H} {G G' : E → F}
    (hf : SmoothNear f 0)
    (hGt : Filter.Tendsto G (𝓝 0) (𝓝 0)) (hG't : Filter.Tendsto G' (𝓝 0) (𝓝 0)) :
    (fun w : E => f (G w) - f (G' w)) =O[𝓝 (0 : E)] (fun w : E => G w - G' w) := by
  obtain ⟨U, hU, h0U, hfU⟩ := hf
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU 0 h0U
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have hcb_sub : Metric.closedBall (0 : F) r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hball
  have hf1 : ContDiffOn ℝ 1 f U := hfU.of_le (by simp)
  have hcont_fderiv : ContinuousOn (fun z : F => ‖fderiv ℝ f z‖) (Metric.closedBall (0 : F) r) :=
    ((hf1.continuousOn_fderiv_of_isOpen hU le_rfl).mono hcb_sub).norm
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : F) r).exists_bound_of_continuousOn hcont_fderiv
  have hdiff : ∀ z ∈ Metric.closedBall (0 : F) r, DifferentiableAt ℝ f z := fun z hz =>
    (hf1.contDiffAt (hU.mem_nhds (hcb_sub hz))).differentiableAt one_ne_zero
  have hbound : ∀ z ∈ Metric.closedBall (0 : F) r, ‖fderiv ℝ f z‖ ≤ C := fun z hz => by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hC z hz
  refine Asymptotics.IsBigO.of_bound C ?_
  have hevG : ∀ᶠ w in 𝓝 (0 : E), G w ∈ Metric.closedBall (0 : F) r :=
    hGt.eventually (Metric.closedBall_mem_nhds 0 hr_pos)
  have hevG' : ∀ᶠ w in 𝓝 (0 : E), G' w ∈ Metric.closedBall (0 : F) r :=
    hG't.eventually (Metric.closedBall_mem_nhds 0 hr_pos)
  filter_upwards [hevG, hevG'] with w hw hw'
  exact (convex_closedBall (0 : F) r).norm_image_sub_le_of_norm_fderiv_le hdiff hbound hw' hw

/-! ## 2. Wirtinger derivatives of holomorphic functions and Taylor uniqueness -/

theorem wirt_zero_fn {m : ℕ} (α β : Fin m → ℕ) (w₀ : Cn m) :
    wirt α β (0 : Cn m → ℂ) w₀ = 0 := by
  have hz : ∀ (l : _root_.List (Fin m)) (γ : Fin m → ℕ)
      (D : Cn m → (Cn m → ℂ) → Cn m → ℂ) (_ : ∀ v, D v 0 = 0),
      l.foldr (fun j g => (D (Cn.e j))^[γ j] g) (0 : Cn m → ℂ) = 0 := by
    intro l γ D hD
    have hiter : ∀ (v : Cn m) (k : ℕ), (D v)^[k] (0 : Cn m → ℂ) = 0 := by
      intro v k
      induction k with
      | zero => rfl
      | succ k ih => simp [ih, hD v]
    induction l with
    | nil => rfl
    | cons j l ih => simp [ih, hiter]
  have hdz0 : ∀ v : Cn m, dzDir v (0 : Cn m → ℂ) = 0 := by
    intro v; funext x; simp [dzDir]
  have hdzb0 : ∀ v : Cn m, dzbarDir v (0 : Cn m → ℂ) = 0 := by
    intro v; funext x; simp [dzbarDir]
  change wirtDir (fun j => Cn.e j) α β (0 : Cn m → ℂ) w₀ = 0
  unfold wirtDir
  rw [hz _ β dzbarDir hdzb0, hz _ α dzDir hdz0]
  rfl

theorem wirt_eq_zero_of_holomorphicNear {m : ℕ} {g : Cn m → ℂ} {w₀ : Cn m}
    (hg : HolomorphicNear g w₀) (α β : Fin m → ℕ) (hβ : β ≠ 0) :
    wirt α β g w₀ = 0 := by
  obtain ⟨j, hj⟩ : ∃ j : Fin m, β j ≠ 0 := by
    by_contra hc
    rw [not_exists] at hc
    exact hβ (funext fun i => not_not.mp (hc i))
  let β' : Fin m → ℕ := β - Pi.single j 1
  have hβ_eq : β' + Pi.single j 1 = β := by
    ext i
    by_cases hij : i = j
    · subst hij
      simp only [β', Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
      omega
    · simp only [β', Pi.add_apply, Pi.sub_apply, Pi.single_eq_of_ne hij]
      omega
  obtain ⟨U, hU, hw₀, hgU⟩ := hg
  have hsmooth : SmoothNear g w₀ := ⟨U, hU, hw₀, hgU.contDiffOn_real hU le_rfl⟩
  have hdzb_ev : dzbar j g =ᶠ[nhds w₀] (0 : Cn m → ℂ) := by
    filter_upwards [hU.mem_nhds hw₀] with y hy
    exact dzbar_of_differentiableAt_complex (hgU.differentiableAt (hU.mem_nhds hy)) j
  rw [← hβ_eq, ← wirt_dzbar j α β' hsmooth]
  rw [wirt_congr_of_eventuallyEq α β' hdzb_ev, wirt_zero_fn]

theorem isHolomorphic_wirtTaylorPoly_of_holomorphicNear {m : ℕ} (N : ℕ) {g : Cn m → ℂ}
    {w₀ : Cn m} (hg : HolomorphicNear g w₀) :
    (wirtTaylorPoly N g w₀).IsHolomorphic := by
  intro α β hc
  rw [zcoeff_wirtTaylorPoly] at hc
  by_contra hβ
  split_ifs at hc with hle
  · have hw0 := wirt_eq_zero_of_holomorphicNear hg α β hβ
    simp [hw0] at hc
  · exact hc rfl

theorem wirtTaylorPoly_eq_iff {m : ℕ} {N : ℕ} {f g : Cn m → ℂ} {w₀ : Cn m} :
    wirtTaylorPoly N f w₀ = wirtTaylorPoly N g w₀ ↔
      ∀ α β : Fin m → ℕ, midxAbs α + midxAbs β ≤ N → wirt α β f w₀ = wirt α β g w₀ := by
  constructor
  · intro h α β hle
    have hc := congrArg (fun P => Poly.zcoeff P α β) h
    simp only [zcoeff_wirtTaylorPoly, hle, ↓reduceIte] at hc
    have hfact_ne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast (midxFact_pos α).ne')
        (by exact_mod_cast (midxFact_pos β).ne')
    exact (div_left_inj' hfact_ne).mp hc
  · intro h
    apply Poly.ext_coeff
    intro α β
    simp only [zcoeff_wirtTaylorPoly]
    split_ifs with hle
    · rw [h α β hle]
    · rfl

/-! ## 3. Taylor jet invariance under composition (Parts 1 & 2) -/

/-- Right-invariance of degree-`≤ N` Taylor jets under composition: if `f` is smooth near `0 ∈ ℂⁿ`
and `G, G'` are smooth near `0 ∈ ℂᵐ` with `G 0 = G' 0 = 0` and the same degree-`≤ N` Taylor
polynomials at `0`, then `f ∘ G` and `f ∘ G'` are smooth near `0` and have the same degree-`≤ N`
Taylor polynomial at `0`. -/
theorem wirtTaylorPoly_comp_eq_of_smoothNear_right {m n : ℕ}
    {f : Cn n → ℂ} {G G' : Cn m → Cn n}
    (hf : SmoothNear f 0) (hG : SmoothNear G 0) (hG' : SmoothNear G' 0)
    (hG0 : G 0 = 0) (hG'0 : G' 0 = 0) (N : ℕ)
    (hT : ∀ k : Fin n, wirtTaylorPoly N (fun w => G w k) 0 =
      wirtTaylorPoly N (fun w => G' w k) 0) :
    wirtTaylorPoly N (f ∘ G) 0 = wirtTaylorPoly N (f ∘ G') 0 := by
  have hcompG : SmoothNear (f ∘ G) 0 := SmoothNear.comp (by simpa [hG0] using hf) hG
  have hcompG' : SmoothNear (f ∘ G') 0 := SmoothNear.comp (by simpa [hG'0] using hf) hG'
  have hcoord_bigO : ∀ k : Fin n,
      (fun w : Cn m => G w k - G' w k) =O[𝓝 0] (fun w : Cn m => ‖w‖ ^ (N + 1)) := by
    intro k
    obtain ⟨UG, hUG, h0UG, hGU⟩ := SmoothNear.coord hG k
    obtain ⟨UG', hUG', h0UG', hG'U⟩ := SmoothNear.coord hG' k
    have h1 := wirtTaylorPoly_isBigO (N := N) hUG h0UG
      (hGU.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
    have h2 := wirtTaylorPoly_isBigO (N := N) hUG' h0UG'
      (hG'U.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
    rw [hT k] at h1
    have hsub : (fun w : Cn m => G w k - G' w k) =
        fun w : Cn m =>
          (G w k - Poly.toFn (wirtTaylorPoly N (fun w => G' w k) 0) w) -
          (G' w k - Poly.toFn (wirtTaylorPoly N (fun w => G' w k) 0) w) := by
      funext w; ring
    rw [hsub]
    exact h1.sub h2
  have hG_sub_bigO : (fun w : Cn m => G w - G' w) =O[𝓝 0] (fun w : Cn m => ‖w‖ ^ (N + 1)) := by
    have hsum_fn : (fun w : Cn m => G w - G' w) =
        ∑ k : Fin n, fun w : Cn m => (G w k - G' w k) • (Cn.e k : Cn n) := by
      funext w
      rw [Finset.sum_apply]
      apply Cn.ext
      intro j
      have heq := Cn.eq_sum_smul_e (G w - G' w)
      have hcoord := congrArg (fun z : Cn n => z j) heq
      simpa using hcoord
    rw [hsum_fn]
    refine Asymptotics.IsBigO.sum fun k _ => ?_
    obtain ⟨C, hC⟩ := (hcoord_bigO k).bound
    refine Asymptotics.IsBigO.of_bound (C * ‖(Cn.e k : Cn n)‖) ?_
    filter_upwards [hC] with w hw
    rw [norm_smul]
    calc ‖G w k - G' w k‖ * ‖(Cn.e k : Cn n)‖
        ≤ (C * ‖‖w‖ ^ (N + 1)‖) * ‖(Cn.e k : Cn n)‖ :=
          mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      _ = C * ‖(Cn.e k : Cn n)‖ * ‖‖w‖ ^ (N + 1)‖ := by ring
  have hf_sub_bigO : (fun w : Cn m => f (G w) - f (G' w)) =O[𝓝 0]
      (fun w : Cn m => ‖w‖ ^ (N + 1)) :=
    (SmoothNear.isBigO_comp_sub_comp hf
      (SmoothNear.tendsto_at_zero hG hG0) (SmoothNear.tendsto_at_zero hG' hG'0)).trans hG_sub_bigO
  obtain ⟨U', hU', h0U', hfG'⟩ := hcompG'
  have hT'_bigO : (fun w : Cn m => f (G' w) - Poly.toFn (wirtTaylorPoly N (f ∘ G') 0) w) =O[𝓝 0]
      (fun w : Cn m => ‖w‖ ^ (N + 1)) :=
    wirtTaylorPoly_isBigO hU' h0U' (hfG'.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
  have hbigO : (fun w : Cn m => (f ∘ G) w - Poly.toFn (wirtTaylorPoly N (f ∘ G') 0) w) =O[𝓝 0]
      (fun w : Cn m => ‖w‖ ^ (N + 1)) := by
    have heq : (fun w : Cn m => (f ∘ G) w - Poly.toFn (wirtTaylorPoly N (f ∘ G') 0) w) =
        fun w : Cn m => (f (G w) - f (G' w)) +
          (f (G' w) - Poly.toFn (wirtTaylorPoly N (f ∘ G') 0) w) := by
      funext w; change f (G w) - _ = _; ring
    rw [heq]
    exact hf_sub_bigO.add hT'_bigO
  obtain ⟨U, hU, h0U, hfG⟩ := hcompG
  exact (wirtTaylorPoly_unique hU h0U (hfG.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
    (totalDegree_wirtTaylorPoly_le N (f ∘ G') 0) hbigO).symm

/-- Left-invariance of degree-`≤ N` Taylor jets under composition: if `f, f'` are smooth near
`0 ∈ ℂⁿ` with `T_N f = T_N f'` at `0`, and `G` is smooth near `0 ∈ ℂᵐ` with `G 0 = 0`, then
`T_N(f ∘ G) = T_N(f' ∘ G)` at `0`. -/
theorem wirtTaylorPoly_comp_eq_of_smoothNear_left {m n : ℕ}
    {f f' : Cn n → ℂ} {G : Cn m → Cn n}
    (hf : SmoothNear f 0) (hf' : SmoothNear f' 0) (hG : SmoothNear G 0)
    (hG0 : G 0 = 0) (N : ℕ)
    (hT : wirtTaylorPoly N f 0 = wirtTaylorPoly N f' 0) :
    wirtTaylorPoly N (f ∘ G) 0 = wirtTaylorPoly N (f' ∘ G) 0 := by
  have hcomp : SmoothNear (f ∘ G) 0 := SmoothNear.comp (by simpa [hG0] using hf) hG
  have hcomp' : SmoothNear (f' ∘ G) 0 := SmoothNear.comp (by simpa [hG0] using hf') hG
  have hf_sub_bigO : (fun z : Cn n => f z - f' z) =O[𝓝 0] (fun z : Cn n => ‖z‖ ^ (N + 1)) := by
    obtain ⟨Uf, hUf, h0Uf, hfU⟩ := hf
    obtain ⟨Uf', hUf', h0Uf', hf'U⟩ := hf'
    have h1 := wirtTaylorPoly_isBigO (N := N) hUf h0Uf
      (hfU.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
    have h2 := wirtTaylorPoly_isBigO (N := N) hUf' h0Uf'
      (hf'U.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
    rw [hT] at h1
    have hsub : (fun z : Cn n => f z - f' z) =
        fun z : Cn n =>
          (f z - Poly.toFn (wirtTaylorPoly N f' 0) z) -
          (f' z - Poly.toFn (wirtTaylorPoly N f' 0) z) := by
      funext z; ring
    rw [hsub]
    exact h1.sub h2
  have hfG_sub_bigO : (fun w : Cn m => f (G w) - f' (G w)) =O[𝓝 0]
      (fun w : Cn m => ‖w‖ ^ (N + 1)) :=
    (hf_sub_bigO.comp_tendsto (SmoothNear.tendsto_at_zero hG hG0)).trans
      ((SmoothNear.isBigO_id_at_zero hG hG0).norm_norm.pow (N + 1))
  obtain ⟨U', hU', h0U', hf'G⟩ := hcomp'
  have hT'_bigO : (fun w : Cn m => f' (G w) - Poly.toFn (wirtTaylorPoly N (f' ∘ G) 0) w) =O[𝓝 0]
      (fun w : Cn m => ‖w‖ ^ (N + 1)) :=
    wirtTaylorPoly_isBigO hU' h0U' (hf'G.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
  have hbigO : (fun w : Cn m => (f ∘ G) w - Poly.toFn (wirtTaylorPoly N (f' ∘ G) 0) w) =O[𝓝 0]
      (fun w : Cn m => ‖w‖ ^ (N + 1)) := by
    have heq : (fun w : Cn m => (f ∘ G) w - Poly.toFn (wirtTaylorPoly N (f' ∘ G) 0) w) =
        fun w : Cn m => (f (G w) - f' (G w)) +
          (f' (G w) - Poly.toFn (wirtTaylorPoly N (f' ∘ G) 0) w) := by
      funext w; change f (G w) - _ = _; ring
    rw [heq]
    exact hfG_sub_bigO.add hT'_bigO
  obtain ⟨U, hU, h0U, hfG⟩ := hcomp
  exact (wirtTaylorPoly_unique hU h0U (hfG.of_le (by simp : ((N + 1 : ℕ) : ℕ∞ω) ≤ ∞))
    (totalDegree_wirtTaylorPoly_le N (f' ∘ G) 0) hbigO).symm

/-! ## 4. Formal Wirtinger composition and polynomial truncation (Part 3) -/

/-- Formal Wirtinger Taylor series `∑_{α,β} (D^α D̄^β f(z₀) / (α! β!)) (z - z₀)^α (z̄ - z̄₀)^β`
of `f : Cn n → ℂ` at `z₀`, in `MvPowerSeries (Fin n ⊕ Fin n) ℂ`. -/
noncomputable def formalWirtingerSeries {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n := 0) :
    MvPowerSeries (Fin n ⊕ Fin n) ℂ :=
  fun d =>
    let α : Fin n → ℕ := fun i => d (Sum.inl i)
    let β : Fin n → ℕ := fun i => d (Sum.inr i)
    wirt α β f z₀ / ((midxFact α : ℂ) * (midxFact β : ℂ))

/-- Formal holomorphic Taylor series `(∑_α (D^α G_k(w₀) / α!) (w - w₀)^α)_{k}` of a map
`G : Cn m → Cn n` at `w₀`, in `(ℂ⟦w₁, …, wₘ⟧)ⁿ`. -/
noncomputable def formalHolSeries {m n : ℕ} (G : Cn m → Cn n) (w₀ : Cn m := 0) :
    Fin n → MvPowerSeries (Fin m) ℂ :=
  fun k d =>
    let α : Fin m → ℕ := fun i => d i
    wirt α 0 (fun w => G w k) w₀ / (midxFact α : ℂ)

/-- Coefficientwise complex conjugate `∑_γ conj(c_γ) w^γ` of `φ ∈ ℂ⟦w₁, …, wₘ⟧`. -/
noncomputable def formalConjSeries {m : ℕ} (φ : MvPowerSeries (Fin m) ℂ) :
    MvPowerSeries (Fin m) ℂ :=
  MvPowerSeries.map (starRingEnd ℂ) φ

/-- Substitution family `(Ghat, conj(Ghat))` on `Fin n ⊕ Fin n`, sending holomorphic variables
`Sum.inl j` to `Ghat j` (in `w`) and antiholomorphic variables `Sum.inr j` to `formalConjSeries (Ghat j)`
(in `w̄`). -/
noncomputable def formalPairSubst {m n : ℕ} (Ghat : Fin n → MvPowerSeries (Fin m) ℂ) :
    Fin n ⊕ Fin n → MvPowerSeries (Fin m ⊕ Fin m) ℂ :=
  Sum.elim
    (fun j => MvPowerSeries.rename Sum.inl (Ghat j))
    (fun j => MvPowerSeries.rename Sum.inr (formalConjSeries (Ghat j)))

/-- Formal composition `Fhat ∘ (Ghat, conj(Ghat)) ∈ ℂ⟦w, w̄⟧` of `Fhat ∈ ℂ⟦z, z̄⟧` with
`Ghat ∈ (ℂ⟦w⟧)ⁿ`. -/
noncomputable def formalComposeWirtinger {m n : ℕ}
    (Fhat : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (Ghat : Fin n → MvPowerSeries (Fin m) ℂ) : MvPowerSeries (Fin m ⊕ Fin m) ℂ :=
  MvPowerSeries.subst (formalPairSubst Ghat) Fhat

/-- Polynomial Wirtinger composition `Q ∘ (P, P̄) ∈ Poly (Fin m)` obtained by substituting
`z_j ↦ P j` and `z̄_j ↦ conjPoly (P j)` into `Q ∈ Poly (Fin n)`. -/
noncomputable def polyComposeWirtinger {m n : ℕ} (Q : Poly (Fin n)) (P : Fin n → Poly (Fin m)) :
    Poly (Fin m) :=
  MvPolynomial.aeval (Sum.elim P (fun j => Poly.conjPoly (P j))) Q

@[simp] theorem constantCoeff_formalHolSeries {m n : ℕ} (G : Cn m → Cn n) (w₀ : Cn m) (k : Fin n) :
    MvPowerSeries.constantCoeff (formalHolSeries G w₀ k) = G w₀ k := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_apply]
  change wirt (0 : Fin m → ℕ) (0 : Fin m → ℕ) (fun w => G w k) w₀ /
      (midxFact (0 : Fin m → ℕ) : ℂ) = G w₀ k
  simp

theorem constantCoeff_formalPairSubst {m n : ℕ} {Ghat : Fin n → MvPowerSeries (Fin m) ℂ}
    (hG : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ghat k) = 0)
    (s : Fin n ⊕ Fin n) :
    MvPowerSeries.constantCoeff (formalPairSubst Ghat s) = 0 := by
  cases s with
  | inl j => simp [formalPairSubst, hG j]
  | inr j =>
    simp only [formalPairSubst, Sum.elim_inr, MvPowerSeries.constantCoeff_rename,
      formalConjSeries]
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hG j, map_zero]

theorem hasSubst_formalPairSubst {m n : ℕ} {Ghat : Fin n → MvPowerSeries (Fin m) ℂ}
    (hG : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ghat k) = 0) :
    MvPowerSeries.HasSubst (formalPairSubst Ghat) :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero (constantCoeff_formalPairSubst hG)

theorem degree_biIdx {ι : Type*} [Fintype ι] (α β : ι → ℕ) :
    (Poly.biIdx α β).degree = midxAbs α + midxAbs β := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
    (fun s _ hs => Finsupp.notMem_support_iff.mp hs), Fintype.sum_sum_type]
  simp [Poly.biIdx_inl, Poly.biIdx_inr, midxAbs]

theorem truncTotal_formalWirtingerSeries {n : ℕ} (N : ℕ) (f : Cn n → ℂ) (z₀ : Cn n) :
    (formalWirtingerSeries f z₀).truncTotal (N + 1) = wirtTaylorPoly N f z₀ := by
  apply Poly.ext_coeff
  intro α β
  change ((formalWirtingerSeries f z₀).truncTotal (N + 1)).coeff (Poly.biIdx α β) =
    Poly.zcoeff (wirtTaylorPoly N f z₀) α β
  rw [zcoeff_wirtTaylorPoly]
  by_cases hle : midxAbs α + midxAbs β ≤ N
  · have hlt : (Poly.biIdx α β).degree < N + 1 := by
      rw [degree_biIdx]; omega
    rw [MvPowerSeries.coeff_truncTotal _ hlt]
    simp [hle]
    rfl
  · have hge : N + 1 ≤ (Poly.biIdx α β).degree := by
      rw [degree_biIdx]; omega
    rw [MvPowerSeries.coeff_truncTotal_eq_zero _ hge]
    simp [hle]

theorem truncTotal_poly_coe {m : ℕ} (N : ℕ) (P : Poly (Fin m)) :
    ((P : MvPowerSeries (Fin m ⊕ Fin m) ℂ)).truncTotal (N + 1) =
      wirtTaylorPoly N (Poly.toFn P) 0 := by
  apply Poly.ext_coeff
  intro α β
  change (((P : MvPowerSeries (Fin m ⊕ Fin m) ℂ)).truncTotal (N + 1)).coeff (Poly.biIdx α β) =
    Poly.zcoeff (wirtTaylorPoly N (Poly.toFn P) 0) α β
  rw [zcoeff_wirtTaylorPoly, Poly.wirt_toFn_zero]
  have hfact_ne : ((midxFact α : ℂ) * (midxFact β : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (midxFact_pos α).ne')
      (by exact_mod_cast (midxFact_pos β).ne')
  rw [mul_div_cancel_right₀ _ hfact_ne]
  by_cases hle : midxAbs α + midxAbs β ≤ N
  · have hlt : (Poly.biIdx α β).degree < N + 1 := by
      rw [degree_biIdx]; omega
    rw [MvPowerSeries.coeff_truncTotal _ hlt, MvPolynomial.coeff_coe]
    simp only [hle, ↓reduceIte]
    rfl
  · have hge : N + 1 ≤ (Poly.biIdx α β).degree := by
      rw [degree_biIdx]; omega
    rw [MvPowerSeries.coeff_truncTotal_eq_zero _ hge]
    simp [hle]

theorem rename_inl_truncTotal_formalHolSeries {m n : ℕ} (N : ℕ) {G : Cn m → Cn n} {w₀ : Cn m}
    (hG : HolomorphicNear G w₀) (k : Fin n) :
    MvPolynomial.rename Sum.inl ((formalHolSeries G w₀ k).truncTotal (N + 1)) =
      wirtTaylorPoly N (fun w => G w k) w₀ := by
  have hk := HolomorphicNear.coord hG k
  apply Poly.ext_coeff
  intro α β
  change (MvPolynomial.rename Sum.inl ((formalHolSeries G w₀ k).truncTotal (N + 1))).coeff
      (Poly.biIdx α β) = Poly.zcoeff (wirtTaylorPoly N (fun w => G w k) w₀) α β
  rw [zcoeff_wirtTaylorPoly]
  by_cases hβ : β = 0
  · subst hβ
    have hmap : (Finsupp.equivFunOnFinite.symm α).mapDomain Sum.inl = Poly.biIdx α 0 := by
      ext s
      cases s with
      | inl i =>
        rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
        rfl
      | inr i =>
        rw [Finsupp.mapDomain_of_notMem_range]
        · rfl
        · rintro ⟨_, h⟩; cases h
    rw [← hmap, MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective]
    have hdeg : (Finsupp.equivFunOnFinite.symm α).degree = midxAbs α := by
      rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
        (fun s _ hs => Finsupp.notMem_support_iff.mp hs)]
      rfl
    simp only [midxAbs_zero, add_zero, midxFact_zero, Nat.cast_one, mul_one]
    by_cases hle : midxAbs α ≤ N
    · have hlt : (Finsupp.equivFunOnFinite.symm α).degree < N + 1 := by
        rw [hdeg]; omega
      rw [MvPowerSeries.coeff_truncTotal _ hlt]
      simp [hle]
      rfl
    · have hge : N + 1 ≤ (Finsupp.equivFunOnFinite.symm α).degree := by
        rw [hdeg]; omega
      rw [MvPowerSeries.coeff_truncTotal_eq_zero _ hge]
      simp [hle]
  · rw [MvPolynomial.coeff_rename_eq_zero]
    · rw [wirt_eq_zero_of_holomorphicNear hk α β hβ]
      simp
    · intro u hu
      obtain ⟨j, hj⟩ : ∃ j : Fin m, β j ≠ 0 := by
        by_contra hc
        rw [not_exists] at hc
        exact hβ (funext fun i => not_not.mp (hc i))
      have h0 : (u.mapDomain Sum.inl) (Sum.inr j) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨_, h⟩; cases h
      have hval := congrArg (fun d : (Fin m ⊕ Fin m) →₀ ℕ => d (Sum.inr j)) hu
      rw [h0] at hval
      exact False.elim (hj hval.symm)

theorem toFn_polyComposeWirtinger {m n : ℕ} (Q : Poly (Fin n)) (P : Fin n → Poly (Fin m))
    (w : Cn m) :
    Poly.toFn (polyComposeWirtinger Q P) w = Poly.toFn Q (Cn.mk fun k => Poly.toFn (P k) w) := by
  let u : Cn n := Cn.mk fun k => Poly.toFn (P k) w
  change Poly.toFn (polyComposeWirtinger Q P) w = Poly.toFn Q u
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp [polyComposeWirtinger, Poly.toFn, Poly.zeval]
  | add q₁ q₂ h₁ h₂ =>
    simp only [polyComposeWirtinger, map_add, Poly.toFn] at h₁ h₂ ⊢
    rw [Poly.zeval_add, h₁, h₂, Poly.zeval_add]
  | mul_X q s ih =>
    simp only [polyComposeWirtinger, map_mul, MvPolynomial.aeval_X, Poly.toFn] at ih ⊢
    rw [Poly.zeval_mul, ih, Poly.zeval_mul]
    congr 1
    cases s with
    | inl k =>
      change Poly.zeval (P k) (fun i => w i) = Poly.zeval (MvPolynomial.X (Sum.inl k)) (fun i => u i)
      simp [u, Poly.toFn, Poly.zeval]
    | inr k =>
      change Poly.zeval (Poly.conjPoly (P k)) (fun i => w i) =
        Poly.zeval (MvPolynomial.X (Sum.inr k)) (fun i => u i)
      change Poly.toFn (Poly.conjPoly (P k)) w = _
      rw [Poly.toFn_conjPoly]
      simp [u, Poly.toFn, Poly.zeval]

private theorem rename_conjPoly_inl {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    Poly.conjPoly (MvPolynomial.rename Sum.inl p) =
      MvPolynomial.rename Sum.inr (MvPolynomial.map (starRingEnd ℂ) p) := by
  unfold Poly.conjPoly
  rw [MvPolynomial.rename_rename, MvPolynomial.map_rename]
  rfl

private theorem coe_map_star {m : ℕ} (p : MvPolynomial (Fin m) ℂ) :
    (MvPolynomial.map (starRingEnd ℂ) p : MvPowerSeries (Fin m) ℂ) =
      MvPowerSeries.map (starRingEnd ℂ) (p : MvPowerSeries (Fin m) ℂ) := by
  ext d
  simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPowerSeries.coeff_map]

theorem toMvPowerSeries_polyComposeWirtinger {m n : ℕ}
    (Q : Poly (Fin n)) (p : Fin n → MvPolynomial (Fin m) ℂ)
    (hp : ∀ k : Fin n, MvPolynomial.constantCoeff (p k) = 0) :
    ((polyComposeWirtinger Q (fun k => MvPolynomial.rename Sum.inl (p k)) :
      Poly (Fin m)) : MvPowerSeries (Fin m ⊕ Fin m) ℂ) =
      formalComposeWirtinger (Q : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
        (fun k => (p k : MvPowerSeries (Fin m) ℂ)) := by
  have hp_ps : ∀ k : Fin n, MvPowerSeries.constantCoeff (p k : MvPowerSeries (Fin m) ℂ) = 0 := by
    intro k
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
      ← MvPolynomial.constantCoeff_eq, hp k]
  have ha := hasSubst_formalPairSubst hp_ps
  rw [formalComposeWirtinger, ← MvPowerSeries.substAlgHom_apply ha,
    MvPowerSeries.substAlgHom_coe ha]
  induction Q using MvPolynomial.induction_on with
  | C c =>
    simp [polyComposeWirtinger, MvPolynomial.algebraMap_eq]
    rfl
  | add q₁ q₂ h₁ h₂ =>
    simp only [polyComposeWirtinger, map_add, MvPolynomial.coe_add] at h₁ h₂ ⊢
    rw [h₁, h₂]
  | mul_X q s ih =>
    simp only [polyComposeWirtinger, map_mul, MvPolynomial.aeval_X, MvPolynomial.coe_mul] at ih ⊢
    rw [ih]
    congr 1
    cases s with
    | inl k =>
      simp only [Sum.elim_inl, formalPairSubst, MvPowerSeries.rename_coe]
    | inr k =>
      simp only [Sum.elim_inr, formalPairSubst, formalConjSeries, rename_conjPoly_inl,
        ← coe_map_star, MvPowerSeries.rename_coe]

private theorem degree_mapDomain_inl {m : ℕ} (d : Fin m →₀ ℕ) :
    (d.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m)).degree = d.degree := by
  have h1 : (d.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m)).degree =
      ∑ s : Fin m ⊕ Fin m, (d.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m)) s := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => Finsupp.notMem_support_iff.mp hs
  have h2 : d.degree = ∑ i : Fin m, d i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [h1, h2, Fintype.sum_sum_type]
  have h0 : ∀ j : Fin m, (d.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m)) (Sum.inr j) = 0 := by
    intro j
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨_, h⟩; cases h
  simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, h0]

private theorem degree_mapDomain_inr {m : ℕ} (d : Fin m →₀ ℕ) :
    (d.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)).degree = d.degree := by
  have h1 : (d.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)).degree =
      ∑ s : Fin m ⊕ Fin m, (d.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)) s := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun s _ hs => Finsupp.notMem_support_iff.mp hs
  have h2 : d.degree = ∑ i : Fin m, d i := by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
  rw [h1, h2, Fintype.sum_sum_type]
  have h0 : ∀ j : Fin m, (d.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)) (Sum.inl j) = 0 := by
    intro j
    rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨_, h⟩; cases h
  simp [Finsupp.mapDomain_apply_of_injective Sum.inr_injective, h0]

private theorem truncTotal_formalPairSubst {m n : ℕ} (N : ℕ)
    (Ghat : Fin n → MvPowerSeries (Fin m) ℂ) (s : Fin n ⊕ Fin n) :
    ((formalPairSubst Ghat s).truncTotal (N + 1) : MvPowerSeries (Fin m ⊕ Fin m) ℂ) =
      formalPairSubst (fun k => ((Ghat k).truncTotal (N + 1) : MvPowerSeries (Fin m) ℂ)) s := by
  ext e
  rw [MvPolynomial.coeff_coe]
  cases s with
  | inl k =>
    simp only [formalPairSubst, Sum.elim_inl, MvPowerSeries.rename_coe, MvPolynomial.coeff_coe]
    by_cases hmem : ∃ d : Fin m →₀ ℕ, d.mapDomain Sum.inl = e
    · obtain ⟨d, rfl⟩ := hmem
      have hdeg := degree_mapDomain_inl d
      let emb : Fin m ↪ Fin m ⊕ Fin m := ⟨Sum.inl, Sum.inl_injective⟩
      have hemb : d.embDomain emb = d.mapDomain Sum.inl := Finsupp.embDomain_eq_mapDomain emb d
      by_cases hlt : d.degree < N + 1
      · have hlt' : (d.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m)).degree < N + 1 := by
          rwa [hdeg]
        have hc : MvPowerSeries.coeff (d.embDomain emb) (MvPowerSeries.rename (R := ℂ) Sum.inl (Ghat k)) =
            (Ghat k).coeff d := MvPowerSeries.coeff_embDomain_rename emb (Ghat k) d
        rw [MvPowerSeries.coeff_truncTotal _ hlt', ← hemb, hc, hemb,
          MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective,
          MvPowerSeries.coeff_truncTotal _ hlt]
      · have hge' : N + 1 ≤ (d.mapDomain (Sum.inl : Fin m → Fin m ⊕ Fin m)).degree := by
          rw [hdeg]; exact not_lt.mp hlt
        rw [MvPowerSeries.coeff_truncTotal_eq_zero _ hge',
          MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective,
          MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hlt)]
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => False.elim (hmem ⟨u, hu⟩)]
      by_cases he : e.degree < N + 1
      · rw [MvPowerSeries.coeff_truncTotal _ he,
          MvPowerSeries.coeff_rename_eq_zero (f := Sum.inl) (Ghat k) hmem]
      · exact MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp he)
  | inr k =>
    simp only [formalPairSubst, Sum.elim_inr, formalConjSeries, ← coe_map_star,
      MvPowerSeries.rename_coe, MvPolynomial.coeff_coe]
    by_cases hmem : ∃ d : Fin m →₀ ℕ, d.mapDomain Sum.inr = e
    · obtain ⟨d, rfl⟩ := hmem
      have hdeg := degree_mapDomain_inr d
      let emb : Fin m ↪ Fin m ⊕ Fin m := ⟨Sum.inr, Sum.inr_injective⟩
      have hemb : d.embDomain emb = d.mapDomain Sum.inr := Finsupp.embDomain_eq_mapDomain emb d
      by_cases hlt : d.degree < N + 1
      · have hlt' : (d.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)).degree < N + 1 := by
          rwa [hdeg]
        have hc : MvPowerSeries.coeff (d.embDomain emb)
              (MvPowerSeries.rename (R := ℂ) Sum.inr (MvPowerSeries.map (starRingEnd ℂ) (Ghat k))) =
            (MvPowerSeries.map (starRingEnd ℂ) (Ghat k)).coeff d :=
          MvPowerSeries.coeff_embDomain_rename emb _ d
        rw [MvPowerSeries.coeff_truncTotal _ hlt', ← hemb, hc, hemb,
          MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective,
          MvPolynomial.coeff_map, MvPowerSeries.coeff_map, MvPowerSeries.coeff_truncTotal _ hlt]
      · have hge' : N + 1 ≤ (d.mapDomain (Sum.inr : Fin m → Fin m ⊕ Fin m)).degree := by
          rw [hdeg]; exact not_lt.mp hlt
        rw [MvPowerSeries.coeff_truncTotal_eq_zero _ hge',
          MvPolynomial.coeff_rename_mapDomain Sum.inr Sum.inr_injective,
          MvPolynomial.coeff_map, MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp hlt),
          map_zero]
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ fun u hu => False.elim (hmem ⟨u, hu⟩)]
      by_cases he : e.degree < N + 1
      · rw [MvPowerSeries.coeff_truncTotal _ he,
          MvPowerSeries.coeff_rename_eq_zero (f := Sum.inr) _ hmem]
      · exact MvPowerSeries.coeff_truncTotal_eq_zero _ (not_lt.mp he)

theorem truncTotal_formalComposeWirtinger {m n : ℕ} (N : ℕ)
    (Fhat : MvPowerSeries (Fin n ⊕ Fin n) ℂ)
    (Ghat : Fin n → MvPowerSeries (Fin m) ℂ)
    (hG : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ghat k) = 0) :
    (formalComposeWirtinger Fhat Ghat).truncTotal (N + 1) =
      ((polyComposeWirtinger (Fhat.truncTotal (N + 1))
        (fun k => MvPolynomial.rename Sum.inl ((Ghat k).truncTotal (N + 1))) :
        Poly (Fin m)) : MvPowerSeries (Fin m ⊕ Fin m) ℂ).truncTotal (N + 1) := by
  have hconst_tr : ∀ k : Fin n, MvPolynomial.constantCoeff ((Ghat k).truncTotal (N + 1)) = 0 := by
    intro k
    rw [MvPowerSeries.constantCoeff_truncTotal_eq_ite]
    simp [hG k]
  rw [toMvPowerSeries_polyComposeWirtinger _ _ hconst_tr]
  unfold formalComposeWirtinger
  rw [MvPowerSeries.truncTotal_subst (constantCoeff_formalPairSubst hG)]
  have hfun : (fun s => (((formalPairSubst Ghat s).truncTotal (N + 1)) :
      MvPowerSeries (Fin m ⊕ Fin m) ℂ)) =
      formalPairSubst (fun k => ((Ghat k).truncTotal (N + 1) : MvPowerSeries (Fin m) ℂ)) :=
    funext (truncTotal_formalPairSubst N Ghat)
  rw [hfun]

theorem truncTotal_formalComposeWirtinger_eq_wirtTaylorPoly {m n : ℕ} (N : ℕ)
    {f : Cn n → ℂ} {G : Cn m → Cn n}
    (hf : SmoothNear f 0) (hG : HolomorphicNear G 0) (hG0 : G 0 = 0)
    (Ghat : Fin n → MvPowerSeries (Fin m) ℂ)
    (hGhat : ∀ k : Fin n, (Ghat k).truncTotal (N + 1) = (formalHolSeries G 0 k).truncTotal (N + 1)) :
    wirtTaylorPoly N (f ∘ G) 0 =
      (formalComposeWirtinger (formalWirtingerSeries f 0) Ghat).truncTotal (N + 1) := by
  have hconst_Ghat : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ghat k) = 0 := by
    intro k
    have hc := congrArg MvPolynomial.constantCoeff (hGhat k)
    rw [MvPowerSeries.constantCoeff_truncTotal_eq_ite,
      MvPowerSeries.constantCoeff_truncTotal_eq_ite] at hc
    simpa [Nat.zero_lt_succ, congrArg (fun z : Cn n => z k) hG0] using hc
  let P_map : Cn m → Cn n := fun w =>
    Cn.mk fun k => Poly.toFn (wirtTaylorPoly N (fun u => G u k) 0) w
  have hP_hol : HolomorphicNear P_map 0 := by
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ 0, ?_⟩
    have hcoord_hol : ∀ k : Fin n,
        Differentiable ℂ (fun w : Cn m => Poly.toFn (wirtTaylorPoly N (fun u => G u k) 0) w) := by
      intro k
      exact Poly.IsHolomorphic.differentiable_toFn
        (isHolomorphic_wirtTaylorPoly_of_holomorphicNear N (HolomorphicNear.coord hG k))
    rw [differentiableOn_univ]
    exact (EuclideanSpace.equiv (Fin n) ℂ).symm.differentiable.comp (differentiable_pi.mpr hcoord_hol)
  have hP0 : P_map 0 = 0 := by
    apply Cn.ext
    intro k
    change Poly.toFn (wirtTaylorPoly N (fun u => G u k) 0) 0 = 0
    have hcoeff := zcoeff_wirtTaylorPoly N (fun u => G u k) 0 0 0
    have hval0 : Poly.toFn (wirtTaylorPoly N (fun u => G u k) 0) 0 =
        Poly.zcoeff (wirtTaylorPoly N (fun u => G u k) 0) 0 0 :=
      Poly.zeval_zero_eq_zcoeff _
    rw [hval0, hcoeff]
    have hg0 : G 0 k = 0 := congrArg (fun z : Cn n => z k) hG0
    simp [hg0]
  have hTP : ∀ k : Fin n,
      wirtTaylorPoly N (fun w => P_map w k) 0 = wirtTaylorPoly N (fun w => G w k) 0 := by
    intro k
    have hfn : (fun w : Cn m => P_map w k) =
        Poly.toFn (wirtTaylorPoly N (fun u => G u k) 0) := rfl
    rw [hfn, ← truncTotal_poly_coe]
    exact (MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero N)).mpr
      ((totalDegree_wirtTaylorPoly_le N (fun u => G u k) 0).trans_lt (Nat.lt_succ_self N))
  have step1 := wirtTaylorPoly_comp_eq_of_smoothNear_right hf
    (HolomorphicNear.smoothNear hG) (HolomorphicNear.smoothNear hP_hol)
    hG0 hP0 N (fun k => (hTP k).symm)
  let QN : Poly (Fin n) := wirtTaylorPoly N f 0
  have hTQ : wirtTaylorPoly N f 0 = wirtTaylorPoly N (Poly.toFn QN) 0 := by
    rw [← truncTotal_poly_coe]
    exact ((MvPowerSeries.truncTotal_coe_eq_self_iff QN (Nat.succ_ne_zero N)).mpr
      ((totalDegree_wirtTaylorPoly_le N f 0).trans_lt (Nat.lt_succ_self N))).symm
  have step2 := wirtTaylorPoly_comp_eq_of_smoothNear_left hf (Poly.smoothNear_toFn QN 0)
    (HolomorphicNear.smoothNear hP_hol) hP0 N hTQ
  let RN : Poly (Fin m) := polyComposeWirtinger QN (fun k => wirtTaylorPoly N (fun u => G u k) 0)
  have hcomp_eq : (Poly.toFn QN ∘ P_map) = Poly.toFn RN := by
    funext w
    exact (toFn_polyComposeWirtinger QN (fun k => wirtTaylorPoly N (fun u => G u k) 0) w).symm
  have hP_eq : (fun k => wirtTaylorPoly N (fun u => G u k) 0) =
      fun k => MvPolynomial.rename Sum.inl ((Ghat k).truncTotal (N + 1)) := by
    funext k
    rw [hGhat k, rename_inl_truncTotal_formalHolSeries N hG k]
  rw [step1, step2, hcomp_eq, ← truncTotal_poly_coe]
  rw [truncTotal_formalComposeWirtinger N (formalWirtingerSeries f 0) Ghat hconst_Ghat]
  rw [truncTotal_formalWirtingerSeries N f 0]
  dsimp only [RN, QN]
  rw [hP_eq]

/-- For `f` smooth near `0 ∈ ℂⁿ` and `G` holomorphic near `0 ∈ ℂᵐ` with `G 0 = 0`, the formal
Wirtinger Taylor series of `f ∘ G` at `0` equals `formalComposeWirtinger (formalWirtingerSeries f 0) (formalHolSeries G 0)`. -/
theorem formalWirtingerSeries_comp {m n : ℕ} {f : Cn n → ℂ} {G : Cn m → Cn n}
    (hf : SmoothNear f 0) (hG : HolomorphicNear G 0) (hG0 : G 0 = 0) :
    formalWirtingerSeries (f ∘ G) 0 =
      formalComposeWirtinger (formalWirtingerSeries f 0) (formalHolSeries G 0) := by
  ext d
  let N : ℕ := d.degree
  have htr := truncTotal_formalComposeWirtinger_eq_wirtTaylorPoly N hf hG hG0
    (formalHolSeries G 0) (fun _ => rfl)
  rw [← truncTotal_formalWirtingerSeries] at htr
  have hc := congrArg (fun P : Poly (Fin m) => P.coeff d) htr
  have hd : d.degree < N + 1 := Nat.lt_succ_self N
  rwa [MvPowerSeries.coeff_truncTotal _ hd, MvPowerSeries.coeff_truncTotal _ hd] at hc

/-- Degree-`≤ N` Taylor polynomial of `f ∘ G` equals the degree-`≤ N` truncation of
`T_N f ∘ (T_N G, conj(T_N G))`. -/
theorem wirtTaylorPoly_comp_eq_truncTotal_polyComposeWirtinger {m n : ℕ} (N : ℕ)
    {f : Cn n → ℂ} {G : Cn m → Cn n}
    (hf : SmoothNear f 0) (hG : HolomorphicNear G 0) (hG0 : G 0 = 0) :
    wirtTaylorPoly N (f ∘ G) 0 =
      ((polyComposeWirtinger (wirtTaylorPoly N f 0)
        (fun k => wirtTaylorPoly N (fun w => G w k) 0) :
        Poly (Fin m)) : MvPowerSeries (Fin m ⊕ Fin m) ℂ).truncTotal (N + 1) := by
  have hGconst : ∀ k : Fin n, MvPowerSeries.constantCoeff (formalHolSeries G 0 k) = 0 := by
    intro k
    rw [constantCoeff_formalHolSeries]
    exact congrArg (fun z : Cn n => z k) hG0
  have hP_eq : (fun k => MvPolynomial.rename Sum.inl ((formalHolSeries G 0 k).truncTotal (N + 1))) =
      fun k => wirtTaylorPoly N (fun w => G w k) 0 :=
    funext fun k => rename_inl_truncTotal_formalHolSeries N hG k
  rw [truncTotal_formalComposeWirtinger_eq_wirtTaylorPoly N hf hG hG0 (formalHolSeries G 0)
    (fun _ => rfl)]
  rw [truncTotal_formalComposeWirtinger N (formalWirtingerSeries f 0) (formalHolSeries G 0) hGconst]
  rw [truncTotal_formalWirtingerSeries, hP_eq]

/-! ## 5. Associativity, translations, and truncated polynomial maps -/

theorem formalComposeWirtinger_comp {m n p : ℕ}
    (Fhat : MvPowerSeries (Fin p ⊕ Fin p) ℂ)
    (Hhat : Fin p → MvPowerSeries (Fin n) ℂ)
    (Ψhat : Fin n → MvPowerSeries (Fin m) ℂ)
    (hH : ∀ k : Fin p, MvPowerSeries.constantCoeff (Hhat k) = 0)
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    formalComposeWirtinger Fhat (fun k => MvPowerSeries.subst Ψhat (Hhat k)) =
      formalComposeWirtinger (formalComposeWirtinger Fhat Hhat) Ψhat := by
  have haH := hasSubst_formalPairSubst hH
  have haΨ := hasSubst_formalPairSubst hΨ
  unfold formalComposeWirtinger
  rw [MvPowerSeries.subst_comp_subst_apply haH haΨ Fhat]
  congr 1
  funext s
  cases s with
  | inl k =>
    change MvPowerSeries.rename Sum.inl (MvPowerSeries.subst Ψhat (Hhat k)) =
      MvPowerSeries.subst (formalPairSubst Ψhat) (MvPowerSeries.rename Sum.inl (Hhat k))
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst]
    rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ)
      (MvPowerSeries.HasSubst.X_comp (f := Sum.inl))]
    rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp (f := Sum.inl)) haΨ]
    congr 1
    funext j
    rw [← MvPowerSeries.rename_eq_subst]
    simpa [formalPairSubst] using (MvPowerSeries.subst_X haΨ (Sum.inl j)).symm
  | inr k =>
    change MvPowerSeries.rename Sum.inr (formalConjSeries (MvPowerSeries.subst Ψhat (Hhat k))) =
      MvPowerSeries.subst (formalPairSubst Ψhat)
        (MvPowerSeries.rename Sum.inr (formalConjSeries (Hhat k)))
    simp only [formalConjSeries]
    rw [MvPowerSeries.map_subst (MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ)]
    rw [MvPowerSeries.rename_eq_subst, MvPowerSeries.rename_eq_subst]
    rw [MvPowerSeries.subst_comp_subst_apply
      ((MvPowerSeries.hasSubst_of_constantCoeff_zero hΨ).map (starRingEnd ℂ))
      (MvPowerSeries.HasSubst.X_comp (f := Sum.inr))]
    rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.HasSubst.X_comp (f := Sum.inr)) haΨ]
    congr 1
    funext j
    rw [← MvPowerSeries.rename_eq_subst]
    simpa [formalPairSubst, formalConjSeries] using (MvPowerSeries.subst_X haΨ (Sum.inr j)).symm

theorem wirt_comp_add_left {n : ℕ} (α β : Fin n → ℕ) (f : Cn n → ℂ) (z₀ w : Cn n) :
    wirt α β (fun x => f (z₀ + x)) w = wirt α β f (z₀ + w) := by
  have hdz : ∀ (v : Cn n) (g : Cn n → ℂ),
      dzDir v (fun x => g (z₀ + x)) = fun x => dzDir v g (z₀ + x) := by
    intro v g; funext x; simp [dzDir, fderiv_comp_add_left]
  have hdzb : ∀ (v : Cn n) (g : Cn n → ℂ),
      dzbarDir v (fun x => g (z₀ + x)) = fun x => dzbarDir v g (z₀ + x) := by
    intro v g; funext x; simp [dzbarDir, fderiv_comp_add_left]
  have hiter : ∀ (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ (v : Cn n) (g : Cn n → ℂ), D v (fun x => g (z₀ + x)) = fun x => D v g (z₀ + x))
      (v : Cn n) (k : ℕ) (g : Cn n → ℂ),
      (D v)^[k] (fun x => g (z₀ + x)) = fun x => (D v)^[k] g (z₀ + x) := by
    intro D hD v k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro g
      rw [Function.iterate_succ_apply' (D v) k, ih g, hD v ((D v)^[k] g)]
      funext x
      rw [Function.iterate_succ_apply' (D v) k g]
  have hfold : ∀ (l : _root_.List (Fin n)) (γ : Fin n → ℕ)
      (D : Cn n → (Cn n → ℂ) → Cn n → ℂ)
      (_ : ∀ (v : Cn n) (g : Cn n → ℂ), D v (fun x => g (z₀ + x)) = fun x => D v g (z₀ + x))
      (g : Cn n → ℂ),
      l.foldr (fun j h => (D (Cn.e j))^[γ j] h) (fun x => g (z₀ + x)) =
        fun x => l.foldr (fun j h => (D (Cn.e j))^[γ j] h) g (z₀ + x) := by
    intro l γ D hD g
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [_root_.List.foldr_cons, ih]
      exact hiter D hD (Cn.e j) (γ j) _
  change wirtDir (fun j => Cn.e j) α β (fun x => f (z₀ + x)) w =
    wirtDir (fun j => Cn.e j) α β f (z₀ + w)
  unfold wirtDir
  rw [hfold _ β dzbarDir hdzb, hfold _ α dzDir hdz]

theorem formalWirtingerSeries_comp_add_left {n : ℕ} (f : Cn n → ℂ) (z₀ : Cn n) :
    formalWirtingerSeries (fun x => f (z₀ + x)) 0 = formalWirtingerSeries f z₀ := by
  ext d
  rw [MvPowerSeries.coeff_apply, MvPowerSeries.coeff_apply]
  dsimp only [formalWirtingerSeries]
  rw [wirt_comp_add_left, add_zero]

theorem smoothNear_comp_add_left {n : ℕ} {f : Cn n → ℂ} {z₀ : Cn n}
    (hf : SmoothNear f z₀) :
    SmoothNear (fun x => f (z₀ + x)) 0 := by
  have hadd : SmoothNear (fun x : Cn n => z₀ + x) 0 :=
    SmoothNear.of_contDiff (contDiff_const.add contDiff_id) 0
  have hf' : SmoothNear f (z₀ + 0) := by simpa using hf
  exact SmoothNear.comp hf' hadd

theorem holomorphicNear_comp_add_left {m n : ℕ} {G : Cn m → Cn n} {w₀ : Cn m}
    (hG : HolomorphicNear G w₀) :
    HolomorphicNear (fun w => G (w₀ + w) - G w₀) 0 := by
  obtain ⟨U, hU, hw₀, hGU⟩ := hG
  refine ⟨(fun w => w₀ + w) ⁻¹' U, hU.preimage (continuous_const.add continuous_id),
    by simpa using hw₀, ?_⟩
  have hcomp : DifferentiableOn ℂ (fun w => G (w₀ + w)) ((fun w => w₀ + w) ⁻¹' U) :=
    hGU.comp ((differentiable_const w₀).add differentiable_id).differentiableOn fun _ hw => hw
  exact hcomp.sub (differentiableOn_const (G w₀))

theorem formalWirtingerSeries_comp_basepoint {m n : ℕ} {f : Cn n → ℂ} {G : Cn m → Cn n}
    {w₀ : Cn m} (hf : SmoothNear f (G w₀)) (hG : HolomorphicNear G w₀) :
    formalWirtingerSeries (fun w => f (G (w₀ + w))) 0 =
      formalComposeWirtinger (formalWirtingerSeries f (G w₀))
        (formalHolSeries (fun w => G (w₀ + w) - G w₀) 0) := by
  have hf0 : SmoothNear (fun z => f (G w₀ + z)) 0 := smoothNear_comp_add_left hf
  have hG0 : HolomorphicNear (fun w => G (w₀ + w) - G w₀) 0 := holomorphicNear_comp_add_left hG
  have heq : (fun w => f (G (w₀ + w))) =
      (fun z => f (G w₀ + z)) ∘ (fun w => G (w₀ + w) - G w₀) := by
    funext w
    simp [add_sub_cancel]
  rw [heq, formalWirtingerSeries_comp hf0 hG0 (by simp),
    formalWirtingerSeries_comp_add_left]

/-- Polynomial truncation map `T_N Ψhat : ℂᵐ → ℂⁿ` associated to a formal holomorphic map
`Ψhat : Fin n → MvPowerSeries (Fin m) ℂ`. -/
noncomputable def formalTruncMap {m n : ℕ} (N : ℕ)
    (Ψhat : Fin n → MvPowerSeries (Fin m) ℂ) (w : Cn m) : Cn n :=
  Cn.mk fun k => Poly.toFn (MvPolynomial.rename Sum.inl ((Ψhat k).truncTotal (N + 1))) w

theorem differentiable_formalTruncMap {m n : ℕ} (N : ℕ)
    (Ψhat : Fin n → MvPowerSeries (Fin m) ℂ) :
    Differentiable ℂ (formalTruncMap N Ψhat) := by
  have hcoord : ∀ k : Fin n,
      Differentiable ℂ (fun w : Cn m =>
        Poly.toFn (MvPolynomial.rename Sum.inl ((Ψhat k).truncTotal (N + 1))) w) := by
    intro k
    refine Poly.IsHolomorphic.differentiable_toFn ?_
    intro α β hc
    by_contra hβ
    obtain ⟨j, hj⟩ : ∃ j : Fin m, β j ≠ 0 := by
      by_contra h0
      rw [not_exists] at h0
      exact hβ (funext fun i => not_not.mp (h0 i))
    change (MvPolynomial.rename Sum.inl ((Ψhat k).truncTotal (N + 1))).coeff (Poly.biIdx α β) ≠ 0 at hc
    rw [MvPolynomial.coeff_rename_eq_zero] at hc
    · exact hc rfl
    · intro u hu
      have h0 : (u.mapDomain Sum.inl) (Sum.inr j) = 0 := by
        rw [Finsupp.mapDomain_of_notMem_range]
        rintro ⟨_, h⟩; cases h
      have hval := congrArg (fun d : (Fin m ⊕ Fin m) →₀ ℕ => d (Sum.inr j)) hu
      rw [h0] at hval
      exact False.elim (hj hval.symm)
  exact (EuclideanSpace.equiv (Fin n) ℂ).symm.differentiable.comp (differentiable_pi.mpr hcoord)

theorem formalTruncMap_zero {m n : ℕ} (N : ℕ)
    {Ψhat : Fin n → MvPowerSeries (Fin m) ℂ}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    formalTruncMap N Ψhat 0 = 0 := by
  apply Cn.ext
  intro k
  change Poly.zeval (MvPolynomial.rename Sum.inl ((Ψhat k).truncTotal (N + 1))) (fun j => (0 : Cn m) j) = 0
  have h0 : (fun j : Fin m => (0 : Cn m) j) = 0 := rfl
  rw [h0, Poly.zeval_zero, ← MvPolynomial.constantCoeff_eq, MvPolynomial.constantCoeff_rename,
    MvPowerSeries.constantCoeff_truncTotal_eq_ite]
  simp [hΨ k]

theorem formalHolSeries_formalTruncMap {m n : ℕ} (N : ℕ)
    (Ψhat : Fin n → MvPowerSeries (Fin m) ℂ) (k : Fin n) :
    formalHolSeries (formalTruncMap N Ψhat) 0 k =
      ((Ψhat k).truncTotal (N + 1) : MvPowerSeries (Fin m) ℂ) := by
  ext d
  rw [MvPowerSeries.coeff_apply, MvPolynomial.coeff_coe]
  let α : Fin m → ℕ := fun i => d i
  change wirt α 0 (fun w => Poly.toFn (MvPolynomial.rename Sum.inl ((Ψhat k).truncTotal (N + 1))) w) 0 /
      (midxFact α : ℂ) = ((Ψhat k).truncTotal (N + 1)).coeff d
  rw [Poly.wirt_toFn_zero]
  have hfact_ne : (midxFact α : ℂ) ≠ 0 := by exact_mod_cast (midxFact_pos α).ne'
  simp only [midxFact_zero, Nat.cast_one, mul_one]
  rw [mul_div_cancel_right₀ _ hfact_ne]
  have hmap : d.mapDomain Sum.inl = Poly.biIdx α 0 := by
    ext s
    cases s with
    | inl i =>
      rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
      rfl
    | inr i =>
      rw [Finsupp.mapDomain_of_notMem_range]
      · rfl
      · rintro ⟨_, h⟩; cases h
  change (MvPolynomial.rename Sum.inl ((Ψhat k).truncTotal (N + 1))).coeff (Poly.biIdx α 0) = _
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain Sum.inl Sum.inl_injective]

theorem truncTotal_formalTruncMap_comp {m n : ℕ} (N : ℕ)
    {f : Cn n → ℂ} {z₀ : Cn n} (hf : SmoothNear f z₀)
    {Ψhat : Fin n → MvPowerSeries (Fin m) ℂ}
    (hΨ : ∀ k : Fin n, MvPowerSeries.constantCoeff (Ψhat k) = 0) :
    wirtTaylorPoly N (fun w => f (z₀ + formalTruncMap N Ψhat w)) 0 =
      (formalComposeWirtinger (formalWirtingerSeries f z₀) Ψhat).truncTotal (N + 1) := by
  have hf0 : SmoothNear (fun z => f (z₀ + z)) 0 := smoothNear_comp_add_left hf
  have hG : HolomorphicNear (formalTruncMap N Ψhat) 0 :=
    ⟨Set.univ, isOpen_univ, Set.mem_univ 0, (differentiable_formalTruncMap N Ψhat).differentiableOn⟩
  have hG0 : formalTruncMap N Ψhat 0 = 0 := formalTruncMap_zero N hΨ
  have htr : ∀ k : Fin n,
      (Ψhat k).truncTotal (N + 1) =
        (formalHolSeries (formalTruncMap N Ψhat) 0 k).truncTotal (N + 1) := by
    intro k
    rw [formalHolSeries_formalTruncMap]
    symm
    rw [MvPowerSeries.truncTotal_coe_eq_self_iff _ (Nat.succ_ne_zero N)]
    exact MvPowerSeries.totalDegree_truncTotal_lt _ (Nat.succ_ne_zero N)
  have heq := truncTotal_formalComposeWirtinger_eq_wirtTaylorPoly N hf0 hG hG0 Ψhat htr
  rwa [formalWirtingerSeries_comp_add_left] at heq

theorem fderiv_formalTruncMap_zero {m n : ℕ} {N : ℕ} (hN : 1 ≤ N)
    (Ψhat : Fin n → MvPowerSeries (Fin m) ℂ) (k : Fin n) (j : Fin m) :
    fderiv ℂ (formalTruncMap N Ψhat) 0 (Cn.e j) k =
      MvPowerSeries.coeff (Finsupp.single j 1) (Ψhat k) := by
  have hdiff := (differentiable_formalTruncMap N Ψhat).differentiableAt (x := (0 : Cn m))
  have hcomp : HasFDerivAt (fun w : Cn m => formalTruncMap N Ψhat w k)
      ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).comp (fderiv ℂ (formalTruncMap N Ψhat) 0)) 0 :=
    (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).hasFDerivAt.comp 0 hdiff.hasFDerivAt
  have hcoord : fderiv ℂ (formalTruncMap N Ψhat) 0 (Cn.e j) k =
      fderiv ℂ (fun w => formalTruncMap N Ψhat w k) 0 (Cn.e j) := by
    rw [hcomp.fderiv]
    rfl
  rw [hcoord]
  have hdz : dz j (fun w => formalTruncMap N Ψhat w k) 0 =
      fderiv ℂ (fun w => formalTruncMap N Ψhat w k) 0 (Cn.e j) := by
    have hdiff_k := (differentiable_formalTruncMap N Ψhat |> fun hd =>
      (EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).differentiable.comp hd).differentiableAt (x := (0 : Cn m))
    exact dz_of_differentiableAt_complex hdiff_k j
  rw [← hdz]
  have hw1 : dz j (fun w => formalTruncMap N Ψhat w k) 0 =
      wirt (Pi.single j 1) 0 (fun w => formalTruncMap N Ψhat w k) 0 := by
    have hsmooth : SmoothNear (fun w => formalTruncMap N Ψhat w k) 0 :=
      (HolomorphicNear.smoothNear (HolomorphicNear.coord ⟨Set.univ, isOpen_univ, Set.mem_univ 0,
        (differentiable_formalTruncMap N Ψhat).differentiableOn⟩ k))
    simpa using (dz_wirt j 0 0 hsmooth)
  rw [hw1]
  have hc := congrArg (fun φ => MvPowerSeries.coeff (Finsupp.single j 1) φ)
    (formalHolSeries_formalTruncMap N Ψhat k)
  rw [MvPowerSeries.coeff_apply, MvPolynomial.coeff_coe,
    MvPowerSeries.coeff_truncTotal _ (by simp; omega)] at hc
  have hfact : midxFact (fun i => (Finsupp.single j 1 : Fin m →₀ ℕ) i) = 1 := by
    change ∏ i : Fin m, ((Finsupp.single j 1 : Fin m →₀ ℕ) i).factorial = 1
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [Finsupp.single_eq_of_ne hij]
  have halpha : (fun i => (Finsupp.single j 1 : Fin m →₀ ℕ) i) = Pi.single j 1 := by
    ext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [Finsupp.single_eq_of_ne hij, Pi.single_eq_of_ne hij]
  dsimp only [formalHolSeries] at hc
  rw [hfact, halpha] at hc
  simpa using hc

end Catlin.Standard.Holomorphic

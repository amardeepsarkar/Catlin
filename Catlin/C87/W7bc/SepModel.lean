import Catlin.C87.W7ba.Standing
import Catlin.C87.W6a.OrdProps
import Catlin.Cited.ConvexHessian
import Catlin.Cited.LeviPseudoconvexDomain
import Catlin.Cited.Ftc
import Catlin.Cited.WirtingerChainRule
import Catlin.Cited.AnalyticGerms
import Catlin.Cited.PolyCoeff

set_option autoImplicit false

open scoped ContDiff ENNReal
open Catlin Catlin.C87

namespace Catlin.C87.W7b

section Helpers

open scoped ComplexConjugate Topology

private theorem convexOn_comp_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hf0 : ∀ x, 0 ≤ f x)
    (hg : ConvexOn ℝ (Set.Ici 0) g) (hmono : MonotoneOn g (Set.Ici 0)) :
    ConvexOn ℝ Set.univ (fun x => g (f x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have hfx : f x ∈ Set.Ici (0 : ℝ) := hf0 x
  have hfy : f y ∈ Set.Ici (0 : ℝ) := hf0 y
  have hfc : f (a • x + b • y) ∈ Set.Ici (0 : ℝ) := hf0 _
  have hfm : a * f x + b * f y ∈ Set.Ici (0 : ℝ) := add_nonneg (mul_nonneg ha hfx) (mul_nonneg hb hfy)
  have h1 : f (a • x + b • y) ≤ a * f x + b * f y := by
    simpa [smul_eq_mul] using hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  calc
    g (f (a • x + b • y)) ≤ g (a * f x + b * f y) := hmono hfc hfm h1
    _ ≤ a * g (f x) + b * g (f y) := by
      simpa [smul_eq_mul] using hg.2 hfx hfy ha hb hab

private theorem convexOn_comp_univ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {g : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f)
    (hg : ConvexOn ℝ Set.univ g) (hmono : Monotone g) :
    ConvexOn ℝ Set.univ (fun x => g (f x)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : f (a • x + b • y) ≤ a * f x + b * f y := by
    simpa [smul_eq_mul] using hf.2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  calc
    g (f (a • x + b • y)) ≤ g (a * f x + b * f y) := hmono h1
    _ ≤ a * g (f x) + b * g (f y) := by
      simpa [smul_eq_mul] using hg.2 (Set.mem_univ (f x)) (Set.mem_univ (f y)) ha hb hab

private theorem leviAt_add {n : ℕ} {f g : Cn n → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ζ ξ η : Cn n) :
    leviAt (fun z => f z + g z) ζ ξ η = leviAt f ζ ξ η + leviAt g ζ ξ η := by
  have hbar : ∀ k : Fin n,
      dzbar k (fun z => f z + g z) =ᶠ[𝓝 ζ] fun z => dzbar k f z + dzbar k g z := by
    intro k
    refine Filter.Eventually.of_forall fun z => ?_
    exact dzbar_add k (hf.differentiable (by norm_num) z) (hg.differentiable (by norm_num) z)
  have hdz : ∀ j k : Fin n,
      dz j (dzbar k (fun z => f z + g z)) ζ =
        dz j (dzbar k f) ζ + dz j (dzbar k g) ζ := by
    intro j k
    rw [dz_congr_of_eventuallyEq (hbar k) j]
    exact dz_add j
      (Catlin.differentiableAt_dzbar_of_contDiffAt_two (hf.contDiffAt) k)
      (Catlin.differentiableAt_dzbar_of_contDiffAt_two (hg.contDiffAt) k)
  simp only [leviAt_def, hdz]
  simp only [add_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]

private theorem leviAt_cplx_add {n : ℕ} {u v : Cn n → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (ζ ξ η : Cn n) :
    leviAt (cplx (fun z => u z + v z)) ζ ξ η =
      leviAt (cplx u) ζ ξ η + leviAt (cplx v) ζ ξ η := by
  have heq : cplx (fun z => u z + v z) = fun z => cplx u z + cplx v z := by
    funext z; simp [cplx]
  rw [heq]
  exact leviAt_add (Complex.ofRealCLM.contDiff.comp hu) (Complex.ofRealCLM.contDiff.comp hv) ζ ξ η

private theorem leviAt_cplx_clm {n : ℕ} (L : Cn n →L[ℝ] ℝ) (ζ ξ η : Cn n) :
    leviAt (cplx L) ζ ξ η = 0 := by
  have hbar : ∀ k : Fin n,
      dzbar k (cplx L) = fun _ => dzbar k (cplx L) 0 := by
    intro k
    funext w
    have hL : ∀ x, HasFDerivAt (cplx L) (Complex.ofRealCLM.comp L) x := fun x =>
      (Complex.ofRealCLM.comp L).hasFDerivAt
    simp [dzbar, dzbarDir, (hL w).fderiv, (hL 0).fderiv]
  have hdz : ∀ j k : Fin n, dz j (dzbar k (cplx L)) ζ = 0 := by
    intro j k
    rw [hbar k]
    simp [dz, dzDir]
  simp [leviAt_def, hdz]

private theorem leviAt_cplx_coord_norm_sq {n : ℕ} (i : Fin n) (ζ ξ : Cn n) :
    (leviAt (cplx (fun z : Cn n => ‖z i‖ ^ 2)) ζ ξ ξ).re = ‖ξ i‖ ^ 2 := by
  have heq : cplx (fun z : Cn n => ‖z i‖ ^ 2) = fun z => z i * conj (z i) := by
    funext z
    apply Complex.ext
    · simp only [cplx_apply, Complex.ofReal_re, Complex.sq_norm, Complex.normSq_apply,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · simp only [cplx_apply, Complex.ofReal_im, Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  have hbar : ∀ k : Fin n,
      dzbar k (fun z : Cn n => z i * conj (z i)) =
        fun z : Cn n => if k = i then z i else 0 := by
    intro k
    funext w
    have h1 : DifferentiableAt ℝ (fun z : Cn n => z i) w :=
      ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
    have h2 : DifferentiableAt ℝ (fun z : Cn n => conj (z i)) w :=
      (Complex.conjCLE.toContinuousLinearMap.comp
        ((EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).restrictScalars ℝ)).differentiableAt
    rw [dzbar_mul h1 h2 k]
    have hzb : dzbar k (fun z : Cn n => z i) w = 0 :=
      Catlin.dzbar_coord k i w
    have hzc : dzbar k (fun z : Cn n => conj (z i)) w = if i = k then 1 else 0 := by
      have hconj := conj_dz k (fun z : Cn n => z i) w
      have hz := Catlin.dz_coord k i w
      rw [hz] at hconj
      by_cases hki : i = k
      · simp [hki] at hconj; simp [hki, hconj.symm]
      · simp [hki] at hconj; simp [hki, hconj.symm]
    rw [hzb, hzc, zero_mul, zero_add]
    by_cases hki : k = i
    · simp [hki]
    · have hik : i ≠ k := fun h => hki h.symm
      simp [hki, hik]
  have hdz : ∀ j k : Fin n,
      dz j (dzbar k (fun z : Cn n => z i * conj (z i))) ζ =
        if j = i ∧ k = i then 1 else 0 := by
    intro j k
    rw [hbar k]
    by_cases hki : k = i
    · simp only [hki, ↓reduceIte, Catlin.dz_coord, and_true]
      by_cases hji : j = i
      · simp [hji]
      · have hij : i ≠ j := fun h => hji h.symm
        simp [hji, hij]
    · simp only [hki, ↓reduceIte, and_false]
      simp [dz, dzDir]
  rw [heq]
  simp only [leviAt_def, hdz]
  have hsum : (∑ j : Fin n, ∑ k : Fin n,
      (if j = i ∧ k = i then (1 : ℂ) else 0) * ξ j * conj (ξ k)) = ξ i * conj (ξ i) := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro hi; exact False.elim (hi (Finset.mem_univ i))
    · intro j _ hji
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  rw [hsum]
  simp [Complex.mul_conj, Complex.sq_norm, Complex.normSq_apply]

private theorem iterate_dzDir_zero_fn : ∀ (u : ℕ) (x : ℂ),
    (dzDir (1 : ℂ))^[u] (0 : ℂ → ℂ) x = 0
  | 0, _ => rfl
  | u + 1, x => by
    have hfun : (dzDir (1 : ℂ))^[u] (0 : ℂ → ℂ) = 0 :=
      funext fun y => iterate_dzDir_zero_fn u y
    rw [Function.iterate_succ_apply', hfun]
    simp [dzDir]

private theorem dzDir_eventuallyEq_1 {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) :
    dzDir (1 : ℂ) f =ᶠ[𝓝 x₀] dzDir (1 : ℂ) g := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hx₀V⟩ := mem_nhds_iff.mp hU_nhds
  refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx => ?_
  have heq : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy => hU_eq y (hVU hy)
  simp [dzDir, heq.fderiv_eq]

private theorem dzbarDir_eventuallyEq_1 {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) :
    dzbarDir (1 : ℂ) f =ᶠ[𝓝 x₀] dzbarDir (1 : ℂ) g := by
  obtain ⟨U, hU_nhds, hU_eq⟩ := Filter.eventually_iff_exists_mem.mp h
  obtain ⟨V, hVU, hVo, hx₀V⟩ := mem_nhds_iff.mp hU_nhds
  refine Filter.eventually_of_mem (hVo.mem_nhds hx₀V) fun x hx => ?_
  have heq : f =ᶠ[𝓝 x] g := Filter.eventually_of_mem (hVo.mem_nhds hx) fun y hy => hU_eq y (hVU hy)
  simp [dzbarDir, heq.fderiv_eq]

private theorem iterate_dzDir_eventuallyEq_1 {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) :
    ∀ u : ℕ, (dzDir (1 : ℂ))^[u] f =ᶠ[𝓝 x₀] (dzDir (1 : ℂ))^[u] g
  | 0 => h
  | u + 1 => by
    simp only [Function.iterate_succ_apply']
    exact dzDir_eventuallyEq_1 (iterate_dzDir_eventuallyEq_1 h u)

private theorem iterate_dzbarDir_eventuallyEq_1 {f g : ℂ → ℂ} {x₀ : ℂ} (h : f =ᶠ[𝓝 x₀] g) :
    ∀ w : ℕ, (dzbarDir (1 : ℂ))^[w] f =ᶠ[𝓝 x₀] (dzbarDir (1 : ℂ))^[w] g
  | 0 => h
  | w + 1 => by
    simp only [Function.iterate_succ_apply']
    exact dzbarDir_eventuallyEq_1 (iterate_dzbarDir_eventuallyEq_1 h w)

private theorem iterate_deriv_differentiableOn {U : Set ℂ} (hU : IsOpen U) :
    ∀ (k : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U → DifferentiableOn ℂ (deriv^[k] f) U
  | 0, _, hf => hf
  | k + 1, f, hf => by
    rw [Function.iterate_succ_apply']
    exact ((iterate_deriv_differentiableOn hU k hf).analyticOnNhd hU).deriv.differentiableOn

private theorem iterate_dzDir_holo_eq {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ (k : ℕ) {f : ℂ → ℂ}, DifferentiableOn ℂ f U →
      (dzDir (1 : ℂ))^[k] f =ᶠ[𝓝 z₀] deriv^[k] f
  | 0, _, _ => Filter.EventuallyEq.rfl
  | k + 1, f, hf => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih := iterate_dzDir_holo_eq hU hz₀ k hf
    have h1 := dzDir_eventuallyEq_1 ih
    have hk_diff : DifferentiableOn ℂ (deriv^[k] f) U := iterate_deriv_differentiableOn hU k hf
    refine h1.trans (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz => ?_)
    have hd : DifferentiableAt ℂ (deriv^[k] f) z := hk_diff.differentiableAt (hU.mem_nhds hz)
    rw [dzDir_of_differentiableAt_complex hd, hd.hasDerivAt.hasFDerivAt.fderiv]
    simp

private theorem iterate_dzbarDir_holo_zero_nhds {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∀ (w : ℕ), 1 ≤ w → (dzbarDir (1 : ℂ))^[w] f =ᶠ[𝓝 z₀] 0
  | 0, hw => absurd hw (by omega)
  | 1, _ => by
    refine Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz => ?_
    exact dzbarDir_of_differentiableAt_complex (hf.differentiableAt (hU.mem_nhds hz)) 1
  | w + 2, _ => by
    have h1 : (dzbarDir (1 : ℂ))^[w + 1] f =ᶠ[𝓝 z₀] 0 :=
      iterate_dzbarDir_holo_zero_nhds hU hz₀ hf (w + 1) (by omega)
    rw [Function.iterate_succ_apply']
    refine (dzbarDir_eventuallyEq_1 h1).trans (Filter.Eventually.of_forall fun z => ?_)
    simp [dzbarDir]

private theorem iterate_dzDir_conj_holo_zero_nhds {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∀ (u : ℕ), 1 ≤ u → (dzDir (1 : ℂ))^[u] (fun z => conj (f z)) =ᶠ[𝓝 z₀] 0
  | 0, hu => absurd hu (by omega)
  | 1, _ => by
    refine Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz => ?_
    have hb : dzbarDir (1 : ℂ) f z = 0 :=
      dzbarDir_of_differentiableAt_complex (hf.differentiableAt (hU.mem_nhds hz)) 1
    have hc := conj_dzbarDir (1 : ℂ) f z
    rw [hb, map_zero] at hc
    exact hc.symm
  | u + 2, _ => by
    have h1 : (dzDir (1 : ℂ))^[u + 1] (fun z => conj (f z)) =ᶠ[𝓝 z₀] 0 :=
      iterate_dzDir_conj_holo_zero_nhds hU hz₀ hf (u + 1) (by omega)
    rw [Function.iterate_succ_apply']
    refine (dzDir_eventuallyEq_1 h1).trans (Filter.Eventually.of_forall fun z => ?_)
    simp [dzDir]

private theorem iterate_dzbarDir_conj_holo_eq {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ∀ w : ℕ, (dzbarDir (1 : ℂ))^[w] (fun z => conj (f z)) =ᶠ[𝓝 z₀] fun z => conj (deriv^[w] f z)
  | 0 => Filter.EventuallyEq.rfl
  | w + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih := iterate_dzbarDir_conj_holo_eq hU hz₀ hf w
    have h1 := dzbarDir_eventuallyEq_1 ih
    have hw_diff : DifferentiableOn ℂ (deriv^[w] f) U := iterate_deriv_differentiableOn hU w hf
    refine h1.trans (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz => ?_)
    have hd : DifferentiableAt ℂ (deriv^[w] f) z := hw_diff.differentiableAt (hU.mem_nhds hz)
    rw [← conj_dzDir (1 : ℂ) (deriv^[w] f) z,
      dzDir_of_differentiableAt_complex hd, hd.hasDerivAt.hasFDerivAt.fderiv]
    simp

private theorem iterate_dzbarDir_holo_mul_conj {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {a : ℂ → ℂ} (ha : DifferentiableOn ℂ a U) :
    ∀ (w : ℕ) {b : ℂ → ℂ}, DifferentiableOn ℂ b U →
      (dzbarDir (1 : ℂ))^[w] (fun z => a z * conj (b z)) =ᶠ[𝓝 z₀]
        fun z => a z * conj (deriv^[w] b z)
  | 0, _, _ => Filter.EventuallyEq.rfl
  | w + 1, b, hb => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih := iterate_dzbarDir_holo_mul_conj hU hz₀ ha w hb
    have h1 := dzbarDir_eventuallyEq_1 ih
    have hbw : DifferentiableOn ℂ (deriv^[w] b) U := iterate_deriv_differentiableOn hU w hb
    refine h1.trans (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz => ?_)
    have haR : DifferentiableAt ℝ a z := (ha.differentiableAt (hU.mem_nhds hz)).restrictScalars ℝ
    have hbwC : DifferentiableAt ℂ (deriv^[w] b) z := hbw.differentiableAt (hU.mem_nhds hz)
    have hbwR : DifferentiableAt ℝ (fun y => conj (deriv^[w] b y)) z :=
      Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z
        (DifferentiableAt.restrictScalars ℝ hbwC)
    rw [dzbarDir_mul haR hbwR 1,
      dzbarDir_of_differentiableAt_complex (ha.differentiableAt (hU.mem_nhds hz)) 1,
      zero_mul, zero_add, ← conj_dzDir (1 : ℂ) (deriv^[w] b) z,
      dzDir_of_differentiableAt_complex hbwC, hbwC.hasDerivAt.hasFDerivAt.fderiv]
    simp

private theorem iterate_dzDir_holo_mul_conj {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b U) :
    ∀ (u : ℕ) {a : ℂ → ℂ}, DifferentiableOn ℂ a U →
      (dzDir (1 : ℂ))^[u] (fun z => a z * conj (b z)) =ᶠ[𝓝 z₀]
        fun z => deriv^[u] a z * conj (b z)
  | 0, _, _ => Filter.EventuallyEq.rfl
  | u + 1, a, ha => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have ih := iterate_dzDir_holo_mul_conj hU hz₀ hb u ha
    have h1 := dzDir_eventuallyEq_1 ih
    have hau : DifferentiableOn ℂ (deriv^[u] a) U := iterate_deriv_differentiableOn hU u ha
    refine h1.trans (Filter.eventually_of_mem (hU.mem_nhds hz₀) fun z hz => ?_)
    have hauC : DifferentiableAt ℂ (deriv^[u] a) z := hau.differentiableAt (hU.mem_nhds hz)
    have hbC : DifferentiableAt ℂ b z := hb.differentiableAt (hU.mem_nhds hz)
    have hbR : DifferentiableAt ℝ (fun y => conj (b y)) z :=
      Complex.conjCLE.toContinuousLinearMap.differentiableAt.comp z
        (DifferentiableAt.restrictScalars ℝ hbC)
    have hzb : dzDir (1 : ℂ) (fun y => conj (b y)) z = 0 := by
      have h0 : dzbarDir (1 : ℂ) b z = 0 := dzbarDir_of_differentiableAt_complex hbC 1
      have hc := conj_dzbarDir (1 : ℂ) b z
      rw [h0, map_zero] at hc
      exact hc.symm
    dsimp only
    rw [dzDir_mul (DifferentiableAt.restrictScalars ℝ hauC) hbR 1, hzb, mul_zero, add_zero,
      dzDir_of_differentiableAt_complex hauC, hauC.hasDerivAt.hasFDerivAt.fderiv]
    simp

private theorem iterate_dzDir_dzbarDir_holo_mul_conj {U : Set ℂ} (hU : IsOpen U) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h U) (u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun z => h z * conj (h z))) =ᶠ[𝓝 z₀]
      fun z => deriv^[u] h z * conj (deriv^[w] h z) := by
  have hw_eq := iterate_dzbarDir_holo_mul_conj hU hz₀ hh w hh
  have hu_eq := iterate_dzDir_eventuallyEq_1 hw_eq u
  have hdw : DifferentiableOn ℂ (deriv^[w] h) U := iterate_deriv_differentiableOn hU w hh
  exact hu_eq.trans (iterate_dzDir_holo_mul_conj hU hz₀ hdw u hh)

private theorem iterate_dz_dzbar_add_zero {f g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) (u w : ℕ) :
    (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] (fun t => f t + g t)) 0 =
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] f) 0 +
      (dzDir (1 : ℂ))^[u] ((dzbarDir (1 : ℂ))^[w] g) 0 :=
  wirtDir_add_on (fun _ : Fin 1 => (1 : ℂ)) (fun _ => u) (fun _ => w) hf hg hU
    (by exact_mod_cast le_top) h0

private theorem iterate_deriv_ne_zero_of_ord_eq {U : Set ℂ} (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) {d : ℕ} (hord : W6.ord f = (d : ℕ∞)) :
    deriv^[d] f 0 ≠ 0 := by
  intro hd0
  have hd_dz : (dzDir (1 : ℂ))^[d] f 0 = 0 := by
    rw [(iterate_dzDir_holo_eq hU h0 d hf).self_of_nhds, hd0]
  have hle : ((d + 1 : ℕ) : ℕ∞) ≤ W6.ord f := by
    rw [W6.ord_complex_eq, W6.le_ordScalar_iff]
    intro u w huw
    cases w with
    | zero =>
      rcases Nat.lt_or_eq_of_le (by omega : u ≤ d) with hlt | rfl
      · have hk : (d : ℕ∞) ≤ W6.ordScalar f := by rw [← W6.ord_complex_eq, hord]
        exact (W6.le_ordScalar_iff.mp hk) u 0 (by omega)
      · exact hd_dz
    | succ w =>
      have hw0 : (dzbarDir (1 : ℂ))^[w + 1] f =ᶠ[𝓝 (0 : ℂ)] 0 :=
        iterate_dzbarDir_holo_zero_nhds hU h0 hf (w + 1) (by omega)
      have hu0 := (iterate_dzDir_eventuallyEq_1 hw0 u).self_of_nhds
      rw [hu0, iterate_dzDir_zero_fn]
  rw [hord] at hle
  have : d + 1 ≤ d := by exact_mod_cast hle
  omega

private theorem ord_pow_holo {δ : ℝ} (hδ : 0 < δ) {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (W6.disc δ)) {d : ℕ} (hord : W6.ord h = (d : ℕ∞))
    {p : ℕ} (_hp : 1 ≤ p) :
    W6.ord (fun t => h t ^ p) = ((p * d : ℕ) : ℕ∞) := by
  have hnc : ¬ (h =ᶠ[𝓝 (0 : ℂ)] 0) := by
    intro h0
    have htop := W6.ord_congr_complex h0
    rw [W6.ord_zero_complex, hord] at htop
    exact ENat.natCast_ne_top d htop
  have hana : AnalyticAt ℂ h 0 :=
    (hh.analyticOnNhd (W6.isOpen_disc δ)) 0 (W6.zero_mem_disc.mpr hδ)
  obtain ⟨m, g, hg_an, hg_ne, hfg⟩ := hana.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hnc
  obtain ⟨V, hV_nhds, hg_an_V⟩ := Filter.eventually_iff_exists_mem.mp hg_an.eventually_analyticAt
  obtain ⟨U, hUV, hUo, h0U⟩ := mem_nhds_iff.mp hV_nhds
  have hg_diff : DifferentiableOn ℂ g U := fun z hz =>
    (hg_an_V z (hUV hz)).differentiableAt.differentiableWithinAt
  have hcongr : h =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ m * g z :=
    hfg.mono fun z hz => by simpa [sub_zero, smul_eq_mul] using hz
  have hm : W6.ord h = (m : ℕ∞) := by
    rw [W6.ord_congr_complex hcongr, W6.ord_pow_mul_of_ne_zero hUo h0U hg_diff hg_ne m]
  rw [hord] at hm
  have hmd : m = d := by exact_mod_cast hm.symm
  subst hmd
  have hp_congr : (fun z : ℂ => h z ^ p) =ᶠ[𝓝 (0 : ℂ)] fun z => z ^ (p * m) * (g z ^ p) :=
    hcongr.mono fun z hz => by
      dsimp only
      rw [hz, mul_pow, ← pow_mul, mul_comm m p]
  have hgp_diff : DifferentiableOn ℂ (fun z => g z ^ p) U := hg_diff.pow p
  have hgp_ne : (g 0) ^ p ≠ 0 := pow_ne_zero p hg_ne
  rw [W6.ord_congr_complex hp_congr, W6.ord_pow_mul_of_ne_zero hUo h0U hgp_diff hgp_ne (p * m)]

private theorem dz_cn1_comp {g : ℂ → ℂ} (x : Cn 1) :
    dz (0 : Fin 1) (fun z : Cn 1 => g (z 0)) x = dzDir (1 : ℂ) g (x 0) := by
  let p : Cn 1 →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ
  by_cases hg : DifferentiableAt ℝ g (x 0)
  · have hcomp : HasFDerivAt (fun z : Cn 1 => g (z 0)) ((fderiv ℝ g (x 0)).comp p) x :=
      hg.hasFDerivAt.comp x p.hasFDerivAt
    have hp1 : p (Cn.e (0 : Fin 1)) = (1 : ℂ) := by simp [p, Cn.e]
    have hpI : p (Complex.I • Cn.e (0 : Fin 1)) = Complex.I := by
      simp [p, Cn.e]
    simp [dz, dzDir, hcomp.fderiv, hp1, hpI]
  · have hnot : ¬ DifferentiableAt ℝ (fun z : Cn 1 => g (z 0)) x := by
      intro hd
      let i : ℂ →L[ℝ] Cn 1 :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e (0 : Fin 1))).restrictScalars ℝ
      have hid : i (x 0) = x := by
        apply Cn.ext
        intro j
        fin_cases j
        simp [i, Cn.e]
      have hdx : DifferentiableAt ℝ (fun z : Cn 1 => g (z 0)) (i (x 0)) := hid.symm ▸ hd
      have hcomp := hdx.comp (x 0) i.differentiableAt
      have heq : ((fun z : Cn 1 => g (z 0)) ∘ i) = g := by
        funext t
        simp [i, Cn.e]
      rw [heq] at hcomp
      exact hg hcomp
    rw [dz, dzDir, fderiv_zero_of_not_differentiableAt hnot,
      dzDir, fderiv_zero_of_not_differentiableAt hg]
    simp

private theorem dzbar_cn1_comp {g : ℂ → ℂ} (x : Cn 1) :
    dzbar (0 : Fin 1) (fun z : Cn 1 => g (z 0)) x = dzbarDir (1 : ℂ) g (x 0) := by
  let p : Cn 1 →L[ℝ] ℂ := (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).restrictScalars ℝ
  by_cases hg : DifferentiableAt ℝ g (x 0)
  · have hcomp : HasFDerivAt (fun z : Cn 1 => g (z 0)) ((fderiv ℝ g (x 0)).comp p) x :=
      hg.hasFDerivAt.comp x p.hasFDerivAt
    have hp1 : p (Cn.e (0 : Fin 1)) = (1 : ℂ) := by simp [p, Cn.e]
    have hpI : p (Complex.I • Cn.e (0 : Fin 1)) = Complex.I := by
      simp [p, Cn.e]
    simp [dzbar, dzbarDir, hcomp.fderiv, hp1, hpI]
  · have hnot : ¬ DifferentiableAt ℝ (fun z : Cn 1 => g (z 0)) x := by
      intro hd
      let i : ℂ →L[ℝ] Cn 1 :=
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (Cn.e (0 : Fin 1))).restrictScalars ℝ
      have hid : i (x 0) = x := by
        apply Cn.ext
        intro j
        fin_cases j
        simp [i, Cn.e]
      have hdx : DifferentiableAt ℝ (fun z : Cn 1 => g (z 0)) (i (x 0)) := hid.symm ▸ hd
      have hcomp := hdx.comp (x 0) i.differentiableAt
      have heq : ((fun z : Cn 1 => g (z 0)) ∘ i) = g := by
        funext t
        simp [i, Cn.e]
      rw [heq] at hcomp
      exact hg hcomp
    rw [dzbar, dzbarDir, fderiv_zero_of_not_differentiableAt hnot,
      dzbarDir, fderiv_zero_of_not_differentiableAt hg]
    simp

private theorem iterate_dz_cn1_comp :
    ∀ (k : ℕ) (g : ℂ → ℂ) (x : Cn 1),
      (dz (0 : Fin 1))^[k] (fun z : Cn 1 => g (z 0)) x = (dzDir (1 : ℂ))^[k] g (x 0)
  | 0, _, _ => rfl
  | k + 1, g, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (dz (0 : Fin 1))^[k] (fun z : Cn 1 => g (z 0)) =
        fun z : Cn 1 => (dzDir (1 : ℂ))^[k] g (z 0) :=
      funext fun z => iterate_dz_cn1_comp k g z
    rw [hfun, dz_cn1_comp]

private theorem iterate_dzbar_cn1_comp :
    ∀ (k : ℕ) (g : ℂ → ℂ) (x : Cn 1),
      (dzbar (0 : Fin 1))^[k] (fun z : Cn 1 => g (z 0)) x = (dzbarDir (1 : ℂ))^[k] g (x 0)
  | 0, _, _ => rfl
  | k + 1, g, x => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    have hfun : (dzbar (0 : Fin 1))^[k] (fun z : Cn 1 => g (z 0)) =
        fun z : Cn 1 => (dzbarDir (1 : ℂ))^[k] g (z 0) :=
      funext fun z => iterate_dzbar_cn1_comp k g z
    rw [hfun, dzbar_cn1_comp]

private theorem cplx_r_comp (γ : ℂ → Cn 3) :
    cplx (fun ζ : Cn 3 => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6) ∘ γ = fun t : ℂ =>
      ((γ t 0 + conj (γ t 0)) + (γ t 1) ^ 2 * conj ((γ t 1) ^ 2)) +
        (γ t 2) ^ 3 * conj ((γ t 2) ^ 3) := by
  funext t
  have h0 : ((2 * (γ t 0).re : ℝ) : ℂ) = γ t 0 + conj (γ t 0) := by
    rw [Complex.add_conj]
  have h1 : ((‖γ t 1‖ ^ 4 : ℝ) : ℂ) = (γ t 1) ^ 2 * conj ((γ t 1) ^ 2) := by
    rw [Complex.mul_conj', norm_pow]; push_cast; ring
  have h2 : ((‖γ t 2‖ ^ 6 : ℝ) : ℂ) = (γ t 2) ^ 3 * conj ((γ t 2) ^ 3) := by
    rw [Complex.mul_conj', norm_pow]; push_cast; ring
  simp only [Function.comp_apply, cplx_apply, Complex.ofReal_add, h0, h1, h2]

end Helpers

/-- [c87:aux:W7b-sep-model] Bounded convex `C^∞` pseudoconvex model domain `Ω = {ϱ < 0} ⊆ ℂ³` coinciding near `0` with `{2 Re ζ₁ + |ζ₂|⁴ + |ζ₃|⁶ < 0}`, having `D₁(0) = 6`, `T₀ = 19`, `T = 22`, and `d = 3`. -/
theorem sepModel (β : ℝ → ℝ) :
    ContDiff ℝ ∞ β →
    (∀ t : ℝ, 0 ≤ β t ∧ β t ≤ 1) →
    (∀ t : ℝ, t ≤ 1 → β t = 0) →
    (∀ t : ℝ, 2 ≤ t → β t = 1) →
    let r : Cn 3 → ℝ := fun ζ => 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6
    let χ₀ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, β u
    let ϱ : Cn 3 → ℝ := fun ζ => r ζ + χ₀ (‖ζ‖ ^ 2)
    let Ω : Set (Cn 3) := {ζ : Cn 3 | ϱ ζ < 0}
    let B : Set (Cn 3) := Metric.ball (0 : Cn 3) 1
    (IsOpen Ω ∧
      IsConnected Ω ∧
      Bornology.IsBounded Ω ∧
      Convex ℝ Ω ∧
      IsDefiningFunction Ω ϱ ∧
      (∀ ζ ∈ frontier Ω, fderiv ℝ ϱ ζ ≠ 0) ∧
      Set.EqOn ϱ r B ∧
      (0 : Cn 3) ∈ frontier Ω ∧
      (∀ ζ ξ : Cn 3, 0 ≤ (leviAt (cplx ϱ) ζ ξ ξ).re) ∧
      LeviPscOn ϱ Set.univ ∧
      IsLeviPseudoconvex Ω ∧
      IsPseudoconvex Ω) ∧
    (Dq ϱ (0 : Cn 3) 1 = 6 ∧
      Dq r (0 : Cn 3) 1 = 6 ∧
      W7a.T0 ϱ (0 : Cn 3) 1 = 19 ∧
      W7a.T ϱ (0 : Cn 3) 1 = 22 ∧
      ∀ S : standing 3,
        S.q = 1 → S.z₀ = 0 → (S.r = ϱ ∨ S.r = r) →
        S.T₀ = 19 ∧ S.T = 22 ∧ S.d = 3) := by
  intro hβ_smooth hβ_bounds hβ_zero hβ_one r χ₀ ϱ Ω B
  have step1 :
      ContDiff ℝ ∞ χ₀ ∧
      (∀ t : ℝ, HasDerivAt χ₀ (∫ u in (0 : ℝ)..t, β u) t) ∧
      (∀ t : ℝ, HasDerivAt (fun s : ℝ => ∫ u in (0 : ℝ)..s, β u) (β t) t) ∧
      ConvexOn ℝ Set.univ χ₀ ∧
      Monotone χ₀ ∧
      (∀ t : ℝ, 0 ≤ ∫ u in (0 : ℝ)..t, β u) ∧
      (∀ t : ℝ, t ≤ 1 → χ₀ t = 0) ∧
      (∀ t : ℝ, 2 ≤ t → (t - 2) ^ 2 / 2 ≤ χ₀ t) := by
    let χ₁ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, β u
    obtain ⟨hχ₁_cd, hχ₁_deriv, _⟩ := Catlin.Cited.ftc (0 : ℝ) hβ_smooth
    obtain ⟨hχ₀_cd, hχ₀_deriv, _⟩ := Catlin.Cited.ftc (0 : ℝ) hχ₁_cd
    have hχ₁_zero : ∀ s : ℝ, s ≤ 1 → χ₁ s = 0 := by
      intro s hs
      have hu0 : Set.EqOn β (fun _ => (0 : ℝ)) (Set.uIcc 0 s) := by
        intro u hu
        apply hβ_zero
        exact hu.2.trans (max_le (by norm_num) hs)
      simpa [χ₁] using intervalIntegral.integral_congr hu0
    have hχ₁_nonneg : ∀ s : ℝ, 0 ≤ χ₁ s := by
      intro s
      by_cases hs : s ≤ 1
      · rw [hχ₁_zero s hs]
      · have hs0 : 0 ≤ s := by linarith
        exact intervalIntegral.integral_nonneg hs0 fun u _ => (hβ_bounds u).1
    have hχ₁_mono : Monotone χ₁ :=
      Catlin.Cited.ftc_primitive_monotone hβ_smooth.continuous (fun u => (hβ_bounds u).1) 0
    have hχ₀_mono : Monotone χ₀ :=
      Catlin.Cited.ftc_primitive_monotone hχ₁_cd.continuous hχ₁_nonneg 0
    have hχ₀_conv : ConvexOn ℝ Set.univ χ₀ :=
      Catlin.Cited.ftc_primitive_convexOn hχ₁_cd.continuous hχ₁_mono 0
    have hχ₀_zero : ∀ t : ℝ, t ≤ 1 → χ₀ t = 0 := by
      intro t ht
      have hs0 : Set.EqOn χ₁ (fun _ => (0 : ℝ)) (Set.uIcc 0 t) := by
        intro s hs
        apply hχ₁_zero
        exact hs.2.trans (max_le (by norm_num) ht)
      simpa [χ₀] using intervalIntegral.integral_congr hs0
    have hχ₁_ge : ∀ s : ℝ, 2 ≤ s → s - 2 ≤ χ₁ s := by
      intro s hs
      have hint1 : IntervalIntegrable β MeasureTheory.volume 0 2 :=
        hβ_smooth.continuous.intervalIntegrable 0 2
      have hint2 : IntervalIntegrable β MeasureTheory.volume 2 s :=
        hβ_smooth.continuous.intervalIntegrable 2 s
      have hsplit : χ₁ s = (∫ u in (0 : ℝ)..2, β u) + ∫ u in (2 : ℝ)..s, β u :=
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have h02 : 0 ≤ ∫ u in (0 : ℝ)..2, β u :=
        intervalIntegral.integral_nonneg (by norm_num) fun u _ => (hβ_bounds u).1
      have h2s : ∫ u in (2 : ℝ)..s, β u = s - 2 := by
        have hcon : Set.EqOn β (fun _ => (1 : ℝ)) (Set.uIcc 2 s) := by
          intro u hu
          apply hβ_one
          have hmin : min 2 s = 2 := min_eq_left hs
          have := hu.1
          linarith
        rw [intervalIntegral.integral_congr hcon, intervalIntegral.integral_const]
        simp
      linarith
    have hχ₀_ge : ∀ t : ℝ, 2 ≤ t → (t - 2) ^ 2 / 2 ≤ χ₀ t := by
      intro t ht
      have hint1 : IntervalIntegrable χ₁ MeasureTheory.volume 0 2 :=
        hχ₁_cd.continuous.intervalIntegrable 0 2
      have hint2 : IntervalIntegrable χ₁ MeasureTheory.volume 2 t :=
        hχ₁_cd.continuous.intervalIntegrable 2 t
      have hsplit : χ₀ t = (∫ s in (0 : ℝ)..2, χ₁ s) + ∫ s in (2 : ℝ)..t, χ₁ s :=
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have h02 : 0 ≤ ∫ s in (0 : ℝ)..2, χ₁ s :=
        intervalIntegral.integral_nonneg (by norm_num) fun s _ => hχ₁_nonneg s
      have h2t_le : ∫ s in (2 : ℝ)..t, (s - 2) ≤ ∫ s in (2 : ℝ)..t, χ₁ s :=
        intervalIntegral.integral_mono_on ht
          ((continuous_id.sub continuous_const).intervalIntegrable 2 t) hint2
          fun s hs => hχ₁_ge s hs.1
      have h2t_eq : ∫ s in (2 : ℝ)..t, (s - 2) = (t - 2) ^ 2 / 2 := by
        have hd : ∀ s ∈ Set.uIcc 2 t,
            HasDerivAt (fun x : ℝ => (x - 2) ^ 2 / 2) (s - 2) s := by
          intro s _
          have h := (((hasDerivAt_id s).sub_const (2 : ℝ)).pow 2).div_const 2
          have hval : (((2 : ℕ) : ℝ) * (s - 2) ^ (2 - 1) * (1 - 0)) / 2 = s - 2 := by ring
          simpa [hval] using h
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((continuous_id.sub continuous_const).intervalIntegrable 2 t)]
        ring
      linarith
    exact ⟨hχ₀_cd, hχ₀_deriv, hχ₁_deriv, hχ₀_conv, hχ₀_mono, hχ₁_nonneg, hχ₀_zero, hχ₀_ge⟩
  have step2 : ContDiff ℝ ∞ ϱ ∧ ConvexOn ℝ Set.univ ϱ := by
    let p0 : Cn 3 →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj 0 : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ)
    let p1 : Cn 3 →L[ℝ] ℂ := (EuclideanSpace.proj 1 : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ
    let p2 : Cn 3 →L[ℝ] ℂ := (EuclideanSpace.proj 2 : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ
    have hnorm1_sq_cd : ContDiff ℝ ∞ (fun ζ : Cn 3 => ‖ζ 1‖ ^ 2) := by
      have heq : (fun ζ : Cn 3 => ‖ζ 1‖ ^ 2) = fun ζ : Cn 3 =>
          (Complex.reCLM (p1 ζ)) ^ 2 + (Complex.imCLM (p1 ζ)) ^ 2 := by
        funext ζ
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [p1, pow_two]
      rw [heq]
      exact ((Complex.reCLM.comp p1).contDiff.pow 2).add
        ((Complex.imCLM.comp p1).contDiff.pow 2)
    have hnorm2_sq_cd : ContDiff ℝ ∞ (fun ζ : Cn 3 => ‖ζ 2‖ ^ 2) := by
      have heq : (fun ζ : Cn 3 => ‖ζ 2‖ ^ 2) = fun ζ : Cn 3 =>
          (Complex.reCLM (p2 ζ)) ^ 2 + (Complex.imCLM (p2 ζ)) ^ 2 := by
        funext ζ
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [p2, pow_two]
      rw [heq]
      exact ((Complex.reCLM.comp p2).contDiff.pow 2).add
        ((Complex.imCLM.comp p2).contDiff.pow 2)
    have hnorm_sq_cd : ContDiff ℝ ∞ (fun ζ : Cn 3 => ‖ζ‖ ^ 2) := by
      have heq : (fun ζ : Cn 3 => ‖ζ‖ ^ 2) = fun ζ : Cn 3 =>
          ∑ i : Fin 3, ((Complex.reCLM ((EuclideanSpace.proj i : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ ζ)) ^ 2 +
            (Complex.imCLM ((EuclideanSpace.proj i : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ ζ)) ^ 2) := by
        funext ζ
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [pow_two]
      rw [heq]
      refine ContDiff.sum fun i _ => ?_
      exact ((Complex.reCLM.comp ((EuclideanSpace.proj i : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ)).contDiff.pow 2).add
        ((Complex.imCLM.comp ((EuclideanSpace.proj i : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ)).contDiff.pow 2)
    have hϱ_cd : ContDiff ℝ ∞ ϱ := by
      have hϱ_eq : ϱ = fun ζ : Cn 3 =>
          (2 * (ζ 0).re + (‖ζ 1‖ ^ 2) ^ 2 + (‖ζ 2‖ ^ 2) ^ 3) + χ₀ (‖ζ‖ ^ 2) := by
        funext ζ
        simp only [ϱ, r]
        ring
      have hlin : ContDiff ℝ ∞ (fun ζ : Cn 3 => 2 * (ζ 0).re) :=
        ((2 : ℝ) • p0).contDiff
      rw [hϱ_eq]
      exact ((hlin.add (hnorm1_sq_cd.pow 2)).add (hnorm2_sq_cd.pow 3)).add
        (step1.1.comp hnorm_sq_cd)
    have hconv_lin : ConvexOn ℝ Set.univ (fun ζ : Cn 3 => 2 * (ζ 0).re) :=
      (((2 : ℝ) • p0).toLinearMap).convexOn convex_univ
    have hconv_n1 : ConvexOn ℝ Set.univ (fun ζ : Cn 3 => ‖ζ 1‖) :=
      (convexOn_univ_norm (E := ℂ)).comp_linearMap p1.toLinearMap
    have hconv_n2 : ConvexOn ℝ Set.univ (fun ζ : Cn 3 => ‖ζ 2‖) :=
      (convexOn_univ_norm (E := ℂ)).comp_linearMap p2.toLinearMap
    have hconv_n : ConvexOn ℝ Set.univ (fun ζ : Cn 3 => ‖ζ‖) := convexOn_univ_norm
    have hconv_pow4 : ConvexOn ℝ Set.univ (fun ζ : Cn 3 => ‖ζ 1‖ ^ 4) :=
      convexOn_comp_nonneg hconv_n1 (fun ζ => norm_nonneg (ζ 1)) (convexOn_pow 4)
        (fun x hx y hy hxy => pow_le_pow_left₀ hx hxy 4)
    have hconv_pow6 : ConvexOn ℝ Set.univ (fun ζ : Cn 3 => ‖ζ 2‖ ^ 6) :=
      convexOn_comp_nonneg hconv_n2 (fun ζ => norm_nonneg (ζ 2)) (convexOn_pow 6)
        (fun x hx y hy hxy => pow_le_pow_left₀ hx hxy 6)
    have hconv_nsq : ConvexOn ℝ Set.univ (fun ζ : Cn 3 => ‖ζ‖ ^ 2) :=
      convexOn_comp_nonneg hconv_n (fun ζ => norm_nonneg ζ) (convexOn_pow 2)
        (fun x hx y hy hxy => pow_le_pow_left₀ hx hxy 2)
    have hconv_chi : ConvexOn ℝ Set.univ (fun ζ : Cn 3 => χ₀ (‖ζ‖ ^ 2)) :=
      convexOn_comp_univ hconv_nsq step1.2.2.2.1 step1.2.2.2.2.1
    have hϱ_conv : ConvexOn ℝ Set.univ ϱ :=
      ((hconv_lin.add hconv_pow4).add hconv_pow6).add hconv_chi
    exact ⟨hϱ_cd, hϱ_conv⟩
  have step3 : Set.EqOn ϱ r B ∧ ϱ 0 = 0 := by
    refine ⟨fun ζ hζ => ?_, ?_⟩
    · have hlt : ‖ζ‖ < 1 := by simpa [B, Metric.mem_ball, dist_zero_right] using hζ
      have hsq : ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg ζ]
      have h0 := step1.2.2.2.2.2.2.1 (‖ζ‖ ^ 2) hsq
      simp [ϱ, h0]
    · have h0 := step1.2.2.2.2.2.2.1 0 (by norm_num)
      simp [ϱ, r, h0]
  have step4 : Bornology.IsBounded Ω := by
    have hsub : Ω ⊆ Metric.ball (0 : Cn 3) 3 := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_zero_right]
      by_contra hge
      push Not at hge
      have hsq : 2 ≤ ‖ζ‖ ^ 2 := by nlinarith
      have hchi := step1.2.2.2.2.2.2.2 (‖ζ‖ ^ 2) hsq
      have hre : -2 * ‖ζ‖ ≤ 2 * (ζ 0).re := by
        have h1 : |(ζ 0).re| ≤ ‖ζ 0‖ := Complex.abs_re_le_norm (ζ 0)
        have h2 : ‖ζ 0‖ ≤ ‖ζ‖ := PiLp.norm_apply_le ζ 0
        have h3 : -(ζ 0).re ≤ |(ζ 0).re| := neg_le_abs _
        linarith
      have hp4 : 0 ≤ ‖ζ 1‖ ^ 4 := by positivity
      have hp6 : 0 ≤ ‖ζ 2‖ ^ 6 := by positivity
      have hpos : 0 < -2 * ‖ζ‖ + (‖ζ‖ ^ 2 - 2) ^ 2 / 2 := by
        have ht : 3 ≤ ‖ζ‖ := hge
        have hpol : 0 < (‖ζ‖ ^ 2 - 2) ^ 2 - 4 * ‖ζ‖ := by
          have h9 : 9 ≤ ‖ζ‖ ^ 2 := by nlinarith
          have h5 : 5 * ‖ζ‖ ^ 2 - 4 * ‖ζ‖ + 4 > 0 := by nlinarith
          nlinarith [sq_nonneg (‖ζ‖ ^ 2 - 4)]
        linarith
      have hϱ_pos : 0 < ϱ ζ := by
        change 0 < 2 * (ζ 0).re + ‖ζ 1‖ ^ 4 + ‖ζ 2‖ ^ 6 + χ₀ (‖ζ‖ ^ 2)
        linarith
      exact not_lt_of_ge hϱ_pos.le hζ
    exact (Metric.isBounded_ball).subset hsub
  have step5 :
      IsOpen Ω ∧
      IsConnected Ω ∧
      Convex ℝ Ω ∧
      IsDefiningFunction Ω ϱ ∧
      (∀ ζ ∈ frontier Ω, fderiv ℝ ϱ ζ ≠ 0) ∧
      (0 : Cn 3) ∈ frontier Ω := by
    have hΩ_open : IsOpen Ω := isOpen_lt step2.1.continuous continuous_const
    have hΩ_conv : Convex ℝ Ω := by
      simpa [Ω] using step2.2.convex_lt 0
    let y0 : Cn 3 := Cn.mk ![(-1 / 2 : ℂ), 0, 0]
    have hy0_ball : y0 ∈ B := by
      rw [Metric.mem_ball, dist_zero_right]
      have hsq : ‖y0‖ ^ 2 = (1 / 4 : ℝ) := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [y0, Fin.sum_univ_three]
        norm_num
      have hlt : ‖y0‖ ^ 2 < 1 ^ 2 := by linarith
      nlinarith [norm_nonneg y0]
    have hy0_val : ϱ y0 = -1 := by
      rw [step3.1 hy0_ball]
      simp [r, y0]
      norm_num
    have hy0_mem : y0 ∈ Ω := by
      change ϱ y0 < 0
      linarith
    have hΩ_conn : IsConnected Ω := ⟨⟨y0, hy0_mem⟩, hΩ_conv.isPreconnected⟩
    have hzero_fderiv : ∀ ζ : Cn 3, ϱ ζ = 0 → fderiv ℝ ϱ ζ ≠ 0 := by
      intro ζ hζ hdf
      have hsub := Catlin.Cited.convexHessian_normed_subgradient step2.2
        (Set.mem_univ ζ) (Set.mem_univ y0) (step2.1.differentiable (by simp) ζ)
      rw [hζ, hdf] at hsub
      simp only [zero_apply, add_zero] at hsub
      linarith
    have hfront : ∀ ζ : Cn 3, ζ ∈ frontier Ω ↔ ϱ ζ = 0 := by
      intro ζ
      constructor
      · intro hζ
        have hcl : ζ ∈ closure Ω := hζ.1
        have hnot : ζ ∉ Ω := by
          have h2 := hζ.2
          rwa [hΩ_open.interior_eq] at h2
        have hle : ϱ ζ ≤ 0 := by
          have hsub : closure Ω ⊆ {z : Cn 3 | ϱ z ≤ 0} :=
            closure_minimal (fun z (hz : ϱ z < 0) => le_of_lt hz)
              (isClosed_le step2.1.continuous continuous_const)
          exact hsub hcl
        have hge : 0 ≤ ϱ ζ := by
          by_contra hlt
          push Not at hlt
          exact hnot hlt
        exact le_antisymm hle hge
      · intro hζ
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_closure_iff]
          intro ε hε
          have ht : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ‖t • (y0 - ζ)‖ < ε := by
            have hny : ‖y0 - ζ‖ + 1 > 0 := by positivity
            refine ⟨min (1 / 2) (ε / (2 * (‖y0 - ζ‖ + 1))), by positivity,
              lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_⟩
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            have hm1 : min (1 / 2) (ε / (2 * (‖y0 - ζ‖ + 1))) ≤ ε / (2 * (‖y0 - ζ‖ + 1)) :=
              min_le_right _ _
            have hmul : min (1 / 2) (ε / (2 * (‖y0 - ζ‖ + 1))) * (‖y0 - ζ‖ + 1) ≤ ε / 2 := by
              calc
                min (1 / 2) (ε / (2 * (‖y0 - ζ‖ + 1))) * (‖y0 - ζ‖ + 1)
                    ≤ (ε / (2 * (‖y0 - ζ‖ + 1))) * (‖y0 - ζ‖ + 1) := by gcongr
                _ = ε / 2 := by field_simp
            nlinarith [norm_nonneg (y0 - ζ)]
          obtain ⟨t, ht0, ht1, hte⟩ := ht
          let w : Cn 3 := (1 - t) • ζ + t • y0
          refine ⟨w, ?_, ?_⟩
          · change ϱ w < 0
            have hc := step2.2.2 (Set.mem_univ ζ) (Set.mem_univ y0)
              (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
            have hc' : ϱ w ≤ (1 - t) * ϱ ζ + t * ϱ y0 := by
              simpa [w, smul_eq_mul] using hc
            rw [hζ, hy0_val] at hc'
            linarith
          · rw [dist_eq_norm]
            have hsubw : ζ - w = t • (ζ - y0) := by
              change ζ - ((1 - t) • ζ + t • y0) = t • (ζ - y0)
              rw [sub_smul, one_smul, smul_sub]
              abel
            rw [hsubw, ← neg_sub y0 ζ, smul_neg, norm_neg]
            exact hte
        · rw [hΩ_open.interior_eq]
          change ¬ (ϱ ζ < 0)
          linarith
    have hdef : IsDefiningFunction Ω ϱ :=
      { smooth := step2.1
        mem_iff := fun _ => Iff.rfl
        frontier_iff := hfront
        fderiv_ne := fun ζ hζ => hzero_fderiv ζ ((hfront ζ).mp hζ) }
    have h0front : (0 : Cn 3) ∈ frontier Ω := (hfront 0).mpr step3.2
    exact ⟨hΩ_open, hΩ_conn, hΩ_conv, hdef, hdef.fderiv_ne, h0front⟩
  have step6 :
      (∀ ζ ξ : Cn 3, 0 ≤ (leviAt (cplx ϱ) ζ ξ ξ).re) ∧
      LeviPscOn ϱ Set.univ ∧
      IsLeviPseudoconvex Ω ∧
      IsPseudoconvex Ω := by
    let p0 : Cn 3 →L[ℝ] ℝ := Complex.reCLM.comp ((EuclideanSpace.proj 0 : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ)
    let p1 : Cn 3 →L[ℝ] ℂ := (EuclideanSpace.proj 1 : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ
    let p2 : Cn 3 →L[ℝ] ℂ := (EuclideanSpace.proj 2 : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ
    have hn1_cd : ContDiff ℝ ∞ (fun ζ : Cn 3 => ‖ζ 1‖ ^ 2) := by
      have heq : (fun ζ : Cn 3 => ‖ζ 1‖ ^ 2) = fun ζ : Cn 3 =>
          (Complex.reCLM (p1 ζ)) ^ 2 + (Complex.imCLM (p1 ζ)) ^ 2 := by
        funext ζ
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [p1, pow_two]
      rw [heq]
      exact ((Complex.reCLM.comp p1).contDiff.pow 2).add
        ((Complex.imCLM.comp p1).contDiff.pow 2)
    have hn2_cd : ContDiff ℝ ∞ (fun ζ : Cn 3 => ‖ζ 2‖ ^ 2) := by
      have heq : (fun ζ : Cn 3 => ‖ζ 2‖ ^ 2) = fun ζ : Cn 3 =>
          (Complex.reCLM (p2 ζ)) ^ 2 + (Complex.imCLM (p2 ζ)) ^ 2 := by
        funext ζ
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [p2, pow_two]
      rw [heq]
      exact ((Complex.reCLM.comp p2).contDiff.pow 2).add
        ((Complex.imCLM.comp p2).contDiff.pow 2)
    have hnall_cd : ContDiff ℝ ∞ (fun ζ : Cn 3 => ‖ζ‖ ^ 2) := by
      have heq : (fun ζ : Cn 3 => ‖ζ‖ ^ 2) = fun ζ : Cn 3 =>
          ∑ i : Fin 3, ((Complex.reCLM ((EuclideanSpace.proj i : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ ζ)) ^ 2 +
            (Complex.imCLM ((EuclideanSpace.proj i : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ ζ)) ^ 2) := by
        funext ζ
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [pow_two]
      rw [heq]
      refine ContDiff.sum fun i _ => ?_
      exact ((Complex.reCLM.comp ((EuclideanSpace.proj i : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ)).contDiff.pow 2).add
        ((Complex.imCLM.comp ((EuclideanSpace.proj i : Cn 3 →L[ℂ] ℂ).restrictScalars ℝ)).contDiff.pow 2)
    have h0_cd : ContDiff ℝ 2 (fun ζ : Cn 3 => 2 * (ζ 0).re) :=
      ((2 : ℝ) • p0).contDiff
    have h1_cd : ContDiff ℝ 2 (fun ζ : Cn 3 => ‖ζ 1‖ ^ 4) := by
      have heq : (fun ζ : Cn 3 => ‖ζ 1‖ ^ 4) = fun ζ => (‖ζ 1‖ ^ 2) ^ 2 := by funext ζ; ring
      rw [heq]
      exact (hn1_cd.pow 2).of_le (by simp)
    have h2_cd : ContDiff ℝ 2 (fun ζ : Cn 3 => ‖ζ 2‖ ^ 6) := by
      have heq : (fun ζ : Cn 3 => ‖ζ 2‖ ^ 6) = fun ζ => (‖ζ 2‖ ^ 2) ^ 3 := by funext ζ; ring
      rw [heq]
      exact (hn2_cd.pow 3).of_le (by simp)
    have h3_cd : ContDiff ℝ 2 (fun ζ : Cn 3 => χ₀ (‖ζ‖ ^ 2)) :=
      (step1.1.comp hnall_cd).of_le (by simp)
    have hlevi : ∀ ζ ξ : Cn 3, 0 ≤ (leviAt (cplx ϱ) ζ ξ ξ).re := by
      intro ζ ξ
      have hϱ_split : ϱ = fun z => ((2 * (z 0).re + ‖z 1‖ ^ 4) + ‖z 2‖ ^ 6) + χ₀ (‖z‖ ^ 2) := by
        funext z; simp [ϱ, r]
      rw [hϱ_split]
      rw [leviAt_cplx_add ((h0_cd.add h1_cd).add h2_cd) h3_cd]
      rw [leviAt_cplx_add (h0_cd.add h1_cd) h2_cd]
      rw [leviAt_cplx_add h0_cd h1_cd]
      simp only [Complex.add_re]
      have hl0 : (leviAt (cplx (fun z : Cn 3 => 2 * (z 0).re)) ζ ξ ξ).re = 0 := by
        have heq : (fun z : Cn 3 => 2 * (z 0).re) = ⇑((2 : ℝ) • p0) := by
          funext z; simp [p0]
        rw [heq, leviAt_cplx_clm ((2 : ℝ) • p0) ζ ξ ξ, Complex.zero_re]
      have hl1 : 0 ≤ (leviAt (cplx (fun z : Cn 3 => ‖z 1‖ ^ 4)) ζ ξ ξ).re := by
        have heq : (fun z : Cn 3 => ‖z 1‖ ^ 4) = (fun t : ℝ => t ^ 2) ∘ (fun z : Cn 3 => ‖z 1‖ ^ 2) := by
          funext z; simp [Function.comp]; ring
        have hsq : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 2) (‖ζ 1‖ ^ 2) := contDiffAt_id.pow 2
        rw [heq, Catlin.leviAt_cplx_comp_real_re hsq (hn1_cd.contDiffAt.of_le (by simp))]
        have hd1 : deriv (fun t : ℝ => t ^ 2) (‖ζ 1‖ ^ 2) = 2 * ‖ζ 1‖ ^ 2 :=
          (((hasDerivAt_id (‖ζ 1‖ ^ 2)).pow 2).deriv).trans (by norm_num)
        have hd2 : deriv (deriv (fun t : ℝ => t ^ 2)) (‖ζ 1‖ ^ 2) = 2 := by
          have hfun : deriv (fun t : ℝ => t ^ 2) = fun t : ℝ => 2 * t := funext fun t =>
            (((hasDerivAt_id t).pow 2).deriv).trans (by norm_num)
          rw [hfun]
          exact (((hasDerivAt_id (‖ζ 1‖ ^ 2)).const_mul 2).deriv).trans (by norm_num)
        rw [hd1, hd2, leviAt_cplx_coord_norm_sq 1 ζ ξ]
        positivity
      have hl2 : 0 ≤ (leviAt (cplx (fun z : Cn 3 => ‖z 2‖ ^ 6)) ζ ξ ξ).re := by
        have heq : (fun z : Cn 3 => ‖z 2‖ ^ 6) = (fun t : ℝ => t ^ 3) ∘ (fun z : Cn 3 => ‖z 2‖ ^ 2) := by
          funext z; simp [Function.comp]; ring
        have hcu : ContDiffAt ℝ 2 (fun t : ℝ => t ^ 3) (‖ζ 2‖ ^ 2) := contDiffAt_id.pow 3
        rw [heq, Catlin.leviAt_cplx_comp_real_re hcu (hn2_cd.contDiffAt.of_le (by simp))]
        have hd1 : deriv (fun t : ℝ => t ^ 3) (‖ζ 2‖ ^ 2) = 3 * (‖ζ 2‖ ^ 2) ^ 2 :=
          (((hasDerivAt_id (‖ζ 2‖ ^ 2)).pow 3).deriv).trans (by norm_num)
        have hd2 : deriv (deriv (fun t : ℝ => t ^ 3)) (‖ζ 2‖ ^ 2) = 6 * ‖ζ 2‖ ^ 2 := by
          have hfun : deriv (fun t : ℝ => t ^ 3) = fun t : ℝ => 3 * t ^ 2 := funext fun t =>
            (((hasDerivAt_id t).pow 3).deriv).trans (by norm_num)
          rw [hfun]
          exact ((((hasDerivAt_id (‖ζ 2‖ ^ 2)).pow 2).const_mul 3).deriv).trans (by norm_num; ring)
        rw [hd1, hd2, leviAt_cplx_coord_norm_sq 2 ζ ξ]
        positivity
      have hl3 : 0 ≤ (leviAt (cplx (fun z : Cn 3 => χ₀ (‖z‖ ^ 2))) ζ ξ ξ).re := by
        have heq : (fun z : Cn 3 => χ₀ (‖z‖ ^ 2)) = χ₀ ∘ (fun z : Cn 3 => ‖z‖ ^ 2) := rfl
        rw [heq, Catlin.leviAt_cplx_comp_real_re (step1.1.contDiffAt.of_le (by simp))
          (hnall_cd.contDiffAt.of_le (by simp))]
        have hd1 : deriv χ₀ (‖ζ‖ ^ 2) = ∫ u in (0 : ℝ)..(‖ζ‖ ^ 2), β u :=
          (step1.2.1 (‖ζ‖ ^ 2)).deriv
        have hd2 : deriv (deriv χ₀) (‖ζ‖ ^ 2) = β (‖ζ‖ ^ 2) := by
          have hfun : deriv χ₀ = fun s : ℝ => ∫ u in (0 : ℝ)..s, β u := by
            funext s; exact (step1.2.1 s).deriv
          rw [hfun]
          exact (step1.2.2.1 (‖ζ‖ ^ 2)).deriv
        have hln : (leviAt (cplx (fun z : Cn 3 => ‖z‖ ^ 2)) ζ ξ ξ).re = ‖ξ‖ ^ 2 := by
          rw [leviAt_cplx_re_eq_leviFormVec, CConvexGromov.leviFormVec_norm_sq]
        rw [hd1, hd2, hln]
        have h1nn := step1.2.2.2.2.2.1 (‖ζ‖ ^ 2)
        have h2nn := (hβ_bounds (‖ζ‖ ^ 2)).1
        positivity
      linarith
    have hpsc_univ : LeviPscOn ϱ Set.univ := fun z _ _ ξ _ => hlevi z ξ
    have hCk : CConvexGromov.HasCkBoundary 2 Ω := fun p hp =>
      ⟨ϱ, Catlin.Cited.leviPseudoconvexDomain_isLocalDefining_of_isDefiningFunction
        step5.2.2.2.1 hp⟩
    have hlevi_dom : IsLeviPseudoconvex Ω :=
      Catlin.Cited.leviPseudoconvexDomain_isLeviPseudoconvex_of_definingFunction_leviPscAt
        step5.1 step5.2.2.2.1
        (fun p hp => hpsc_univ p (Set.mem_univ p) ((step5.2.2.2.1.frontier_iff p).mp hp))
    have hpsc_dom : IsPseudoconvex Ω :=
      Catlin.Cited.leviPseudoconvexDomain_isPseudoconvex_of_definingFunction_leviPscAt
        step5.1 step4 hCk step5.2.2.2.1
        (fun p hp => hpsc_univ p (Set.mem_univ p) ((step5.2.2.2.1.frontier_iff p).mp hp))
    exact ⟨hlevi, hpsc_univ, hlevi_dom, hpsc_dom⟩
  have step7 :
      ∀ V : W6.SetGerm0 3, V.IsVarietyGerm 1 →
        W6.varietyContact 1 (cplx r) V ≤
          ⨆ C ∈ V.irredComponents, W6.componentContact (cplx r) C := by
    classical
    intro V hV
    obtain ⟨hfin, hsup, hirred, hdim_eq, _⟩ := Catlin.Cited.analyticGerms.1 hV.1
    have hne_fs : hfin.toFinset.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hbot : V = ⊥ := by rw [hsup, hem]; simp
      exact hV.ne_bot hbot
    have hne_irred : V.irredComponents.Nonempty := by
      obtain ⟨W, hW⟩ := hne_fs
      exact ⟨W, hfin.mem_toFinset.mp hW⟩
    have hVdim : V.dimWithBot = ((1 : ℕ) : WithBot ℕ) := hV.2
    have hex_one : ∃ W ∈ hfin.toFinset, W.dimWithBot = ((1 : ℕ) : WithBot ℕ) := by
      by_contra hnone
      push Not at hnone
      have hle0 : hfin.toFinset.sup W6.SetGerm.dimWithBot ≤ ((0 : ℕ) : WithBot ℕ) := by
        refine Finset.sup_le fun W hW => ?_
        have hW_le : W.dimWithBot ≤ ((1 : ℕ) : WithBot ℕ) := by
          rw [← hVdim, hdim_eq]
          exact Finset.le_sup hW
        have hW_ne := hnone W hW
        cases hWd : W.dimWithBot with
        | bot => exact bot_le
        | coe k =>
          rw [hWd] at hW_le hW_ne
          have hk_le : k ≤ 1 := WithBot.coe_le_coe.mp hW_le
          have hk_ne : k ≠ 1 := fun h => hW_ne (by rw [h]; rfl)
          exact WithBot.coe_le_coe.mpr (by omega)
      rw [← hdim_eq, hVdim] at hle0
      have : (1 : ℕ) ≤ 0 := WithBot.coe_le_coe.mp hle0
      omega
    obtain ⟨W₁, hW₁_mem, hW₁_dim⟩ := hex_one
    have hbot_eq : ({(0 : Cn 3)} : Set (Cn 3)) = ((⊥ : Submodule ℂ (Cn 3)) : Set (Cn 3)) := by
      ext z; simp
    let A0 : W6.SetGerm0 3 := W6.SetGerm.ofSet {(0 : Cn 3)}
    have hA0_ana : A0.IsAnalyticGerm := by
      change (W6.SetGerm.ofSet {(0 : Cn 3)} : W6.SetGerm0 3).IsAnalyticGerm
      rw [hbot_eq]
      exact W6.SetGerm.isAnalyticGerm_submodule ⊥
    have hA0_dim : A0.dimWithBot = ((0 : ℕ) : WithBot ℕ) := by
      change (W6.SetGerm.ofSet {(0 : Cn 3)} : W6.SetGerm0 3).dimWithBot = ((0 : ℕ) : WithBot ℕ)
      rw [hbot_eq, W6.SetGerm.dimWithBot_submodule, finrank_bot]
    have hdim1 : ∀ C ∈ V.irredComponents, C.dimWithBot = ((1 : ℕ) : WithBot ℕ) := by
      intro C hC
      have hC_fs : C ∈ hfin.toFinset := hfin.mem_toFinset.mpr hC
      have hC_irred : C.IsIrreducibleAnalyticGerm := hC.1
      have hC_ne : C.dimWithBot ≠ ⊥ :=
        (Catlin.Cited.analyticGerms.1 hC_irred.1).2.2.2.2.1 hC_irred.2.1
      have hC_le : C.dimWithBot ≤ ((1 : ℕ) : WithBot ℕ) := by
        rw [← hVdim, hdim_eq]
        exact Finset.le_sup hC_fs
      cases hCd : C.dimWithBot with
      | bot => exact False.elim (hC_ne hCd)
      | coe k =>
        rw [hCd] at hC_le
        have hk : k ≤ 1 := WithBot.coe_le_coe.mp hC_le
        rcases Nat.eq_zero_or_pos k with rfl | hk1
        · exfalso
          have hC_mb : (0 : Cn 3) ∈ C.rep := by
            rw [← W6.SetGerm.memBase_ofSet, C.ofSet_rep]
            exact hC_irred.1.memBase_of_ne_bot hC_irred.2.1
          have hA0_le_C : A0 ≤ C := by
            rw [← C.ofSet_rep, W6.SetGerm.ofSet_le_iff]
            exact Filter.Eventually.of_forall fun z hz => by
              rw [Set.mem_singleton_iff] at hz
              rw [hz]
              exact hC_mb
          have hA0_eq_C : A0 = C := by
            by_contra hne
            have hlt : A0 < C := lt_of_le_of_ne hA0_le_C hne
            have hdrop := Catlin.Cited.analyticGerms.2.1 hC_irred hA0_ana hlt
            rw [hA0_dim, hCd] at hdrop
            exact lt_irrefl _ hdrop
          have hW₁_irred : W₁.IsIrreducibleAnalyticGerm := (hfin.mem_toFinset.mp hW₁_mem).1
          have hW₁_mb : (0 : Cn 3) ∈ W₁.rep := by
            rw [← W6.SetGerm.memBase_ofSet, W₁.ofSet_rep]
            exact hW₁_irred.1.memBase_of_ne_bot hW₁_irred.2.1
          have hA0_le_W₁ : A0 ≤ W₁ := by
            rw [← W₁.ofSet_rep, W6.SetGerm.ofSet_le_iff]
            exact Filter.Eventually.of_forall fun z hz => by
              rw [Set.mem_singleton_iff] at hz
              rw [hz]
              exact hW₁_mb
          have hne_CW : W₁ ≠ C := by
            intro heq
            rw [heq, hCd] at hW₁_dim
            simp at hW₁_dim
          have hW₁_er : W₁ ∈ hfin.toFinset.erase C := Finset.mem_erase.mpr ⟨hne_CW, hW₁_mem⟩
          have hC_le_er : C ≤ (hfin.toFinset.erase C).sup id := by
            calc
              C = A0 := hA0_eq_C.symm
              _ ≤ W₁ := hA0_le_W₁
              _ ≤ (hfin.toFinset.erase C).sup id := Finset.le_sup (f := id) hW₁_er
          exact hirred C hC_fs hC_le_er
        · have hk_eq : k = 1 := by omega
          subst hk_eq
          rfl
    have hadm : ∀ S : W6.Gr (3 + 1 - 1) 3, W6.admissiblePlane V S := by
      intro S
      have hS : S = W6.Gr.top 3 := Subsingleton.elim S (W6.Gr.top 3)
      have hS_top : (W6.SetGerm.ofSet (S : Set (Cn 3)) : W6.SetGerm0 3) = ⊤ := by
        rw [hS]
        change W6.SetGerm.ofSet ((⊤ : Submodule ℂ (Cn 3)) : Set (Cn 3)) = ⊤
        have huniv : ((⊤ : Submodule ℂ (Cn 3)) : Set (Cn 3)) = Set.univ := by ext; simp
        rw [huniv]
        rfl
      dsimp only [W6.admissiblePlane]
      rw [hS_top, inf_top_eq]
      exact ⟨hV.1, hne_irred, hdim1⟩
    have heq_slice : ∀ S : W6.Gr (3 + 1 - 1) 3,
        W6.sliceContact (cplx r) V S =
          ⨆ C ∈ V.irredComponents, W6.componentContact (cplx r) C := by
      intro S
      have hS : S = W6.Gr.top 3 := Subsingleton.elim S (W6.Gr.top 3)
      have hS_top : (W6.SetGerm.ofSet (S : Set (Cn 3)) : W6.SetGerm0 3) = ⊤ := by
        rw [hS]
        change W6.SetGerm.ofSet ((⊤ : Submodule ℂ (Cn 3)) : Set (Cn 3)) = ⊤
        have huniv : ((⊤ : Submodule ℂ (Cn 3)) : Set (Cn 3)) = Set.univ := by ext; simp
        rw [huniv]
        rfl
      rw [W6.sliceContact_of_admissible (cplx r) (hadm S), hS_top, inf_top_eq]
    have hgen : W6.HasGenericValueOn {S : W6.Gr (3 + 1 - 1) 3 | W6.admissiblePlane V S}
        (W6.sliceContact (cplx r) V)
        (⨆ C ∈ V.irredComponents, W6.componentContact (cplx r) C) :=
      ⟨Set.univ, isOpen_univ, dense_univ, fun S _ => hadm S, fun S _ => heq_slice S⟩
    rw [W6.varietyContact_eq_of_hasGenericValueOn (by norm_num) hgen]
  have step8 :
      ∀ {γ : ℂ → Cn 3} {δ : ℝ}, 0 < δ → DifferentiableOn ℂ γ (W6.disc δ) →
        γ 0 = 0 → ¬ (γ =ᶠ[nhds (0 : ℂ)] 0) →
        (cplx r ∘ γ = fun t : ℂ =>
          γ t 0 + starRingEnd ℂ (γ t 0) +
            (γ t 1) ^ 2 * starRingEnd ℂ ((γ t 1) ^ 2) +
            (γ t 2) ^ 3 * starRingEnd ℂ ((γ t 2) ^ 3)) ∧
        W6.ord γ = min (W6.ord (fun t => γ t 0))
          (min (W6.ord (fun t => γ t 1)) (W6.ord (fun t => γ t 2))) := by
    intro γ δ _ _ _ _
    refine ⟨?_, ?_⟩
    · exact cplx_r_comp γ
    · rw [W6.ord_cn_eq]
      apply le_antisymm
      · exact le_min (iInf_le _ (0 : Fin 3)) (le_min (iInf_le _ (1 : Fin 3)) (iInf_le _ (2 : Fin 3)))
      · refine le_iInf fun i => ?_
        fin_cases i
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans (min_le_right _ _)
  have step9 :
      ∀ {γ : ℂ → Cn 3} {δ : ℝ}, 0 < δ → DifferentiableOn ℂ γ (W6.disc δ) →
        γ 0 = 0 → W6.ord (cplx r ∘ γ) ≤ W6.ord (fun t => γ t 0) := by
    intro γ δ hδ hdiff h0
    let γ₁ : ℂ → ℂ := fun t => γ t 0
    let γ₂ : ℂ → ℂ := fun t => γ t 1
    let γ₃ : ℂ → ℂ := fun t => γ t 2
    let h₂ : ℂ → ℂ := fun t => γ₂ t ^ 2
    let h₃ : ℂ → ℂ := fun t => γ₃ t ^ 3
    have hγ₁ : DifferentiableOn ℂ γ₁ (W6.disc δ) :=
      (EuclideanSpace.proj (0 : Fin 3) : Cn 3 →L[ℂ] ℂ).differentiable.comp_differentiableOn hdiff
    have hγ₂ : DifferentiableOn ℂ γ₂ (W6.disc δ) :=
      (EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).differentiable.comp_differentiableOn hdiff
    have hγ₃ : DifferentiableOn ℂ γ₃ (W6.disc δ) :=
      (EuclideanSpace.proj (2 : Fin 3) : Cn 3 →L[ℂ] ℂ).differentiable.comp_differentiableOn hdiff
    have hh₂ : DifferentiableOn ℂ h₂ (W6.disc δ) := hγ₂.pow 2
    have hh₃ : DifferentiableOn ℂ h₃ (W6.disc δ) := hγ₃.pow 3
    have hγ₁0 : γ₁ 0 = 0 := by simp [γ₁, h0]
    have hh₂0 : h₂ 0 = 0 := by simp [h₂, γ₂, h0]
    have hh₃0 : h₃ 0 = 0 := by simp [h₃, γ₃, h0]
    cases hm : W6.ord γ₁ with
    | top => exact le_top
    | coe d₁ =>
      have hd₁_pos : 1 ≤ d₁ := by
        have h1 : (1 : ℕ∞) ≤ W6.ord γ₁ := by
          rw [W6.ord_complex_eq]
          exact W6.one_le_ordScalar_of_eq_zero hγ₁0
        rw [hm] at h1
        exact_mod_cast h1
      have hne_d₁ : (dzDir (1 : ℂ))^[d₁] γ₁ 0 ≠ 0 := by
        rw [(iterate_dzDir_holo_eq (W6.isOpen_disc δ) (W6.zero_mem_disc.mpr hδ) d₁ hγ₁).self_of_nhds]
        exact iterate_deriv_ne_zero_of_ord_eq (W6.isOpen_disc δ) (W6.zero_mem_disc.mpr hδ) hγ₁ hm
      have hU : IsOpen (W6.disc δ) := W6.isOpen_disc δ
      have h0U : (0 : ℂ) ∈ W6.disc δ := W6.zero_mem_disc.mpr hδ
      have hcd₁ : ContDiffOn ℝ ∞ γ₁ (W6.disc δ) := (hγ₁.contDiffOn hU).restrict_scalars ℝ
      have hcd_c1 : ContDiffOn ℝ ∞ (fun t => starRingEnd ℂ (γ₁ t)) (W6.disc δ) :=
        Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hcd₁
      have hcd_h2 : ContDiffOn ℝ ∞ h₂ (W6.disc δ) := (hh₂.contDiffOn hU).restrict_scalars ℝ
      have hcd_h2c : ContDiffOn ℝ ∞ (fun t => h₂ t * starRingEnd ℂ (h₂ t)) (W6.disc δ) :=
        hcd_h2.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hcd_h2)
      have hcd_h3 : ContDiffOn ℝ ∞ h₃ (W6.disc δ) := (hh₃.contDiffOn hU).restrict_scalars ℝ
      have hcd_h3c : ContDiffOn ℝ ∞ (fun t => h₃ t * starRingEnd ℂ (h₃ t)) (W6.disc δ) :=
        hcd_h3.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hcd_h3)
      have hf_eq : cplx r ∘ γ = fun t =>
          ((γ₁ t + starRingEnd ℂ (γ₁ t)) + h₂ t * starRingEnd ℂ (h₂ t)) +
            h₃ t * starRingEnd ℂ (h₃ t) :=
        cplx_r_comp γ
      have hc1 : (dzDir (1 : ℂ))^[d₁] (fun t => starRingEnd ℂ (γ₁ t)) 0 = 0 := by
        simpa using (iterate_dzDir_conj_holo_zero_nhds hU h0U hγ₁ d₁ hd₁_pos).self_of_nhds
      have hc2 : (dzDir (1 : ℂ))^[d₁] (fun t => h₂ t * starRingEnd ℂ (h₂ t)) 0 = 0 := by
        have hev := (iterate_dzDir_dzbarDir_holo_mul_conj hU h0U hh₂ d₁ 0).self_of_nhds
        simpa [hh₂0] using hev
      have hc3 : (dzDir (1 : ℂ))^[d₁] (fun t => h₃ t * starRingEnd ℂ (h₃ t)) 0 = 0 := by
        have hev := (iterate_dzDir_dzbarDir_holo_mul_conj hU h0U hh₃ d₁ 0).self_of_nhds
        simpa [hh₃0] using hev
      have hsum : (dzDir (1 : ℂ))^[d₁] (cplx r ∘ γ) 0 = (dzDir (1 : ℂ))^[d₁] γ₁ 0 := by
        rw [hf_eq]
        change (dzDir (1 : ℂ))^[d₁] ((dzbarDir (1 : ℂ))^[0] _) 0 = _
        rw [iterate_dz_dzbar_add_zero hU h0U ((hcd₁.add hcd_c1).add hcd_h2c) hcd_h3c d₁ 0]
        rw [iterate_dz_dzbar_add_zero hU h0U (hcd₁.add hcd_c1) hcd_h2c d₁ 0]
        rw [iterate_dz_dzbar_add_zero hU h0U hcd₁ hcd_c1 d₁ 0]
        simp only [Function.iterate_zero, id_eq]
        rw [hc1, hc2, hc3, add_zero, add_zero, add_zero]
      have hne_f : (dzDir (1 : ℂ))^[d₁] ((dzbarDir (1 : ℂ))^[0] (cplx r ∘ γ)) 0 ≠ 0 := by
        simpa [hsum] using hne_d₁
      rw [W6.ord_complex_eq]
      exact (W6.ordScalar_le_of_ne_zero hne_f).trans (by simp)
  have step10 :
      ∀ {γ : ℂ → Cn 3} {δ : ℝ}, 0 < δ → DifferentiableOn ℂ γ (W6.disc δ) →
        γ 0 = 0 →
        W6.ord (cplx r ∘ γ) ≤ 4 * W6.ord (fun t => γ t 1) ∧
        W6.ord (cplx r ∘ γ) ≤ 6 * W6.ord (fun t => γ t 2) := by
    intro γ δ hδ hdiff h0
    let γ₁ : ℂ → ℂ := fun t => γ t 0
    let γ₂ : ℂ → ℂ := fun t => γ t 1
    let γ₃ : ℂ → ℂ := fun t => γ t 2
    let h₂ : ℂ → ℂ := fun t => γ₂ t ^ 2
    let h₃ : ℂ → ℂ := fun t => γ₃ t ^ 3
    have hγ₁ : DifferentiableOn ℂ γ₁ (W6.disc δ) :=
      (EuclideanSpace.proj (0 : Fin 3) : Cn 3 →L[ℂ] ℂ).differentiable.comp_differentiableOn hdiff
    have hγ₂ : DifferentiableOn ℂ γ₂ (W6.disc δ) :=
      (EuclideanSpace.proj (1 : Fin 3) : Cn 3 →L[ℂ] ℂ).differentiable.comp_differentiableOn hdiff
    have hγ₃ : DifferentiableOn ℂ γ₃ (W6.disc δ) :=
      (EuclideanSpace.proj (2 : Fin 3) : Cn 3 →L[ℂ] ℂ).differentiable.comp_differentiableOn hdiff
    have hh₂ : DifferentiableOn ℂ h₂ (W6.disc δ) := hγ₂.pow 2
    have hh₃ : DifferentiableOn ℂ h₃ (W6.disc δ) := hγ₃.pow 3
    have hU : IsOpen (W6.disc δ) := W6.isOpen_disc δ
    have h0U : (0 : ℂ) ∈ W6.disc δ := W6.zero_mem_disc.mpr hδ
    have hcd₁ : ContDiffOn ℝ ∞ γ₁ (W6.disc δ) := (hγ₁.contDiffOn hU).restrict_scalars ℝ
    have hcd_c1 : ContDiffOn ℝ ∞ (fun t => starRingEnd ℂ (γ₁ t)) (W6.disc δ) :=
      Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hcd₁
    have hcd_h2 : ContDiffOn ℝ ∞ h₂ (W6.disc δ) := (hh₂.contDiffOn hU).restrict_scalars ℝ
    have hcd_h2c : ContDiffOn ℝ ∞ (fun t => h₂ t * starRingEnd ℂ (h₂ t)) (W6.disc δ) :=
      hcd_h2.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hcd_h2)
    have hcd_h3 : ContDiffOn ℝ ∞ h₃ (W6.disc δ) := (hh₃.contDiffOn hU).restrict_scalars ℝ
    have hcd_h3c : ContDiffOn ℝ ∞ (fun t => h₃ t * starRingEnd ℂ (h₃ t)) (W6.disc δ) :=
      hcd_h3.mul (Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hcd_h3)
    have hf_eq : cplx r ∘ γ = fun t =>
        ((γ₁ t + starRingEnd ℂ (γ₁ t)) + h₂ t * starRingEnd ℂ (h₂ t)) +
          h₃ t * starRingEnd ℂ (h₃ t) :=
      cplx_r_comp γ
    have hdiag : ∀ a : ℕ, 1 ≤ a →
        (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[a] (cplx r ∘ γ)) 0 =
          ((‖deriv^[a] h₂ 0‖ ^ 2 + ‖deriv^[a] h₃ 0‖ ^ 2 : ℝ) : ℂ) := by
      intro a ha
      rw [hf_eq]
      rw [iterate_dz_dzbar_add_zero hU h0U ((hcd₁.add hcd_c1).add hcd_h2c) hcd_h3c a a]
      rw [iterate_dz_dzbar_add_zero hU h0U (hcd₁.add hcd_c1) hcd_h2c a a]
      rw [iterate_dz_dzbar_add_zero hU h0U hcd₁ hcd_c1 a a]
      have hterm1 : (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[a] γ₁) 0 = 0 := by
        have hw0 := iterate_dzbarDir_holo_zero_nhds hU h0U hγ₁ a ha
        have hu0 := (iterate_dzDir_eventuallyEq_1 hw0 a).self_of_nhds
        rw [hu0, iterate_dzDir_zero_fn]
      have hterm2 : (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[a] (fun t => starRingEnd ℂ (γ₁ t))) 0 = 0 := by
        have hw := iterate_dzbarDir_conj_holo_eq hU h0U hγ₁ a
        have hu := (iterate_dzDir_eventuallyEq_1 hw a).self_of_nhds
        have hda : DifferentiableOn ℂ (deriv^[a] γ₁) (W6.disc δ) :=
          iterate_deriv_differentiableOn hU a hγ₁
        have hz := (iterate_dzDir_conj_holo_zero_nhds hU h0U hda a ha).self_of_nhds
        simpa [hu] using hz
      have hterm3 : (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[a] (fun t => h₂ t * starRingEnd ℂ (h₂ t))) 0 =
          ((‖deriv^[a] h₂ 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [(iterate_dzDir_dzbarDir_holo_mul_conj hU h0U hh₂ a a).self_of_nhds]
        simp [Complex.mul_conj, Complex.sq_norm, Complex.normSq_apply]
      have hterm4 : (dzDir (1 : ℂ))^[a] ((dzbarDir (1 : ℂ))^[a] (fun t => h₃ t * starRingEnd ℂ (h₃ t))) 0 =
          ((‖deriv^[a] h₃ 0‖ ^ 2 : ℝ) : ℂ) := by
        rw [(iterate_dzDir_dzbarDir_holo_mul_conj hU h0U hh₃ a a).self_of_nhds]
        simp [Complex.mul_conj, Complex.sq_norm, Complex.normSq_apply]
      rw [hterm1, hterm2, hterm3, hterm4, zero_add, zero_add]
      push_cast
      rfl
    refine ⟨?_, ?_⟩
    · cases hk₂ : W6.ord γ₂ with
      | top => exact le_top
      | coe d₂ =>
        have hd₂_pos : 1 ≤ d₂ := by
          have h1 : (1 : ℕ∞) ≤ W6.ord γ₂ := by
            rw [W6.ord_complex_eq]
            exact W6.one_le_ordScalar_of_eq_zero (by simp [γ₂, h0])
          rw [hk₂] at h1
          exact_mod_cast h1
        have hord_h2 : W6.ord h₂ = ((2 * d₂ : ℕ) : ℕ∞) :=
          ord_pow_holo hδ hγ₂ hk₂ (by norm_num)
        have hne_h2 : deriv^[2 * d₂] h₂ 0 ≠ 0 :=
          iterate_deriv_ne_zero_of_ord_eq hU h0U hh₂ hord_h2
        have hpos : 0 < ‖deriv^[2 * d₂] h₂ 0‖ ^ 2 + ‖deriv^[2 * d₂] h₃ 0‖ ^ 2 := by
          have hpos2 : 0 < ‖deriv^[2 * d₂] h₂ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_h2)
          have hnn3 : 0 ≤ ‖deriv^[2 * d₂] h₃ 0‖ ^ 2 := sq_nonneg _
          linarith
        have hne_f : (dzDir (1 : ℂ))^[2 * d₂] ((dzbarDir (1 : ℂ))^[2 * d₂] (cplx r ∘ γ)) 0 ≠ 0 := by
          rw [hdiag (2 * d₂) (by omega)]
          exact Complex.ofReal_ne_zero.mpr hpos.ne'
        rw [W6.ord_complex_eq]
        refine (W6.ordScalar_le_of_ne_zero hne_f).trans ?_
        norm_cast
        omega
    · cases hk₃ : W6.ord γ₃ with
      | top => exact le_top
      | coe d₃ =>
        have hd₃_pos : 1 ≤ d₃ := by
          have h1 : (1 : ℕ∞) ≤ W6.ord γ₃ := by
            rw [W6.ord_complex_eq]
            exact W6.one_le_ordScalar_of_eq_zero (by simp [γ₃, h0])
          rw [hk₃] at h1
          exact_mod_cast h1
        have hord_h3 : W6.ord h₃ = ((3 * d₃ : ℕ) : ℕ∞) :=
          ord_pow_holo hδ hγ₃ hk₃ (by norm_num)
        have hne_h3 : deriv^[3 * d₃] h₃ 0 ≠ 0 :=
          iterate_deriv_ne_zero_of_ord_eq hU h0U hh₃ hord_h3
        have hpos : 0 < ‖deriv^[3 * d₃] h₂ 0‖ ^ 2 + ‖deriv^[3 * d₃] h₃ 0‖ ^ 2 := by
          have hpos3 : 0 < ‖deriv^[3 * d₃] h₃ 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne_h3)
          have hnn2 : 0 ≤ ‖deriv^[3 * d₃] h₂ 0‖ ^ 2 := sq_nonneg _
          linarith
        have hne_f : (dzDir (1 : ℂ))^[3 * d₃] ((dzbarDir (1 : ℂ))^[3 * d₃] (cplx r ∘ γ)) 0 ≠ 0 := by
          rw [hdiag (3 * d₃) (by omega)]
          exact Complex.ofReal_ne_zero.mpr hpos.ne'
        rw [W6.ord_complex_eq]
        refine (W6.ordScalar_le_of_ne_zero hne_f).trans ?_
        norm_cast
        omega
  have step11 : Dq r (0 : Cn 3) 1 ≤ 6 := by
    rw [Dq_eq_iSup_zero (by norm_num) (by norm_num) r 0, W6.shiftedDefining_zero_base]
    refine iSup₂_le fun V hV => ?_
    refine (step7 V hV).trans ?_
    refine iSup₂_le fun C _ => iSup₂_le fun γ hγ => ?_
    have hγ_lt : W6.ord γ < ⊤ := hγ.ord_lt_top
    have hγ_one : (1 : ℕ∞) ≤ W6.ord γ := hγ.one_le_ord
    obtain ⟨δ, hδ, hdiff, h0, hnc, _⟩ := hγ
    have h8 := (step8 hδ hdiff h0 hnc).2
    have h9 := step9 hδ hdiff h0
    have h10 := step10 hδ hdiff h0
    have hord_le : W6.ord (cplx r ∘ γ) ≤ 6 * W6.ord γ := by
      rw [h8]
      rcases min_choice (W6.ord (fun t => γ t 0))
          (min (W6.ord (fun t => γ t 1)) (W6.ord (fun t => γ t 2))) with h | h
      · rw [h]
        calc
          W6.ord (cplx r ∘ γ) ≤ W6.ord (fun t => γ t 0) := h9
          _ = 1 * W6.ord (fun t => γ t 0) := (one_mul _).symm
          _ ≤ 6 * W6.ord (fun t => γ t 0) := mul_le_mul_of_nonneg_right (by norm_num) zero_le
      · rw [h]
        rcases min_choice (W6.ord (fun t => γ t 1)) (W6.ord (fun t => γ t 2)) with h2 | h3
        · rw [h2]
          calc
            W6.ord (cplx r ∘ γ) ≤ 4 * W6.ord (fun t => γ t 1) := h10.1
            _ ≤ 6 * W6.ord (fun t => γ t 1) := mul_le_mul_of_nonneg_right (by norm_num) zero_le
        · rw [h3]
          exact h10.2
    obtain ⟨d, hd_eq⟩ := ENat.ne_top_iff_exists.mp (ne_of_lt hγ_lt)
    have hd_pos : 1 ≤ d := by
      have h1 : (1 : ℕ∞) ≤ (d : ℕ∞) := hd_eq.symm ▸ hγ_one
      exact_mod_cast h1
    have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd_top : (d : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top d
    have hord_le' : ((W6.ord (cplx r ∘ γ) : ℕ∞) : ℝ≥0∞) ≤ 6 * (d : ℝ≥0∞) := by
      have h6 : W6.ord (cplx r ∘ γ) ≤ ((6 * d : ℕ) : ℕ∞) := by
        have h6' : (6 : ℕ∞) * (d : ℕ∞) = ((6 * d : ℕ) : ℕ∞) := by norm_cast
        rw [← h6', hd_eq]
        exact hord_le
      cases hf : W6.ord (cplx r ∘ γ) with
      | top =>
        rw [hf] at h6
        exact False.elim (ENat.natCast_ne_top (6 * d) (top_unique h6))
      | coe m =>
        rw [hf] at h6
        have hm : m ≤ 6 * d := by exact_mod_cast h6
        exact_mod_cast hm
    unfold W6.branchContactRatio
    rw [← hd_eq]
    have hd_cast : (((d : ℕ∞) : ℝ≥0∞)) = (d : ℝ≥0∞) := by simp
    rw [hd_cast, ENNReal.div_le_iff_le_mul (Or.inl hd0) (Or.inl hd_top)]
    exact hord_le'
  have step12 : Dq r (0 : Cn 3) 1 = 6 ∧ Dq ϱ (0 : Cn 3) 1 = 6 := by
    have hge : (6 : ℝ≥0∞) ≤ Dq r (0 : Cn 3) 1 := by
      let w0 : Cn 3 := Cn.e (2 : Fin 3)
      have hw0 : w0 ≠ 0 := by
        intro h
        have := congrArg (fun v : Cn 3 => v 2) h
        simp [w0, Cn.e] at this
      let L : W6.Gr 1 3 :=
        ⟨Submodule.span ℂ ({w0} : Set (Cn 3)), by rw [finrank_span_singleton hw0]⟩
      let V : W6.SetGerm0 3 := W6.SetGerm.ofSet (L : Set (Cn 3))
      have hV : (V : W6.SetGerm 3 0).IsVarietyGerm 1 := W6.SetGerm.isVarietyGerm_gr L
      have hV_le : W6.varietyContactAt 1 r 0 V ≤ Dq r 0 1 :=
        le_Dq_of_isVarietyGerm (by norm_num) (by norm_num) r 0 hV
      rw [W6.varietyContactAt, W6.shiftedDefining_zero_base, W6.SetGerm.subBase_zero] at hV_le
      have hV_eq : W6.varietyContact 1 (cplx r) V = W6.componentContact (cplx r) V := by
        have hadm : ∀ S : W6.Gr (3 + 1 - 1) 3,
            V ⊓ W6.SetGerm.ofSet (S : Set (Cn 3)) = W6.SetGerm.ofSet (L : Set (Cn 3)) := by
          intro S
          have hS : S = W6.Gr.top 3 := Subsingleton.elim S (W6.Gr.top 3)
          rw [hS]
          have hS_top : (W6.SetGerm.ofSet (W6.Gr.top 3 : Set (Cn 3)) : W6.SetGerm0 3) = ⊤ := by
            change W6.SetGerm.ofSet ((⊤ : Submodule ℂ (Cn 3)) : Set (Cn 3)) = ⊤
            have huniv : ((⊤ : Submodule ℂ (Cn 3)) : Set (Cn 3)) = Set.univ := by ext; simp
            rw [huniv]
            rfl
          rw [hS_top, inf_top_eq]
        have hgen : W6.HasGenericValueOn
            {S : W6.Gr (3 + 1 - 1) 3 | W6.admissiblePlane V S}
            (W6.sliceContact (cplx r) V) (W6.componentContact (cplx r) V) :=
          ⟨Set.univ, isOpen_univ, dense_univ,
            fun S _ => W6.admissiblePlane_of_inter_eq_line L (hadm S),
            fun S _ => W6.sliceContact_of_inter_eq_line (cplx r) L (hadm S)⟩
        exact W6.varietyContact_eq_of_hasGenericValueOn (by norm_num) hgen
      let γ : ℂ → Cn 3 := fun t => t • w0
      have hγ : W6.IsBranchParam V γ := W6.isBranchParam_linear_ray hw0
      have hbr_le : W6.branchContactRatio (cplx r) γ ≤ W6.componentContact (cplx r) V :=
        le_iSup₂ (f := fun (γ' : ℂ → Cn 3) (_ : W6.IsBranchParam V γ') =>
          W6.branchContactRatio (cplx r) γ') γ hγ
      have hord_γ : W6.ord γ = 1 := by
        rw [W6.ord_cn_eq]
        have h0 : W6.ordScalar (fun t : ℂ => γ t 0) = ⊤ := by
          have heq : (fun t : ℂ => γ t 0) = 0 := by
            funext t
            have hne : ¬ ((0 : Fin 3) = (2 : Fin 3)) := by decide
            simp [γ, w0, Cn.e, hne]
          rw [heq]
          exact W6.ordScalar_zero
        have h1 : W6.ordScalar (fun t : ℂ => γ t 1) = ⊤ := by
          have heq : (fun t : ℂ => γ t 1) = 0 := by
            funext t
            have hne : ¬ ((1 : Fin 3) = (2 : Fin 3)) := by decide
            simp [γ, w0, Cn.e, hne]
          rw [heq]
          exact W6.ordScalar_zero
        have h2 : W6.ordScalar (fun t : ℂ => γ t 2) = 1 := by
          have heq : (fun t : ℂ => γ t 2) = fun t : ℂ => t ^ 1 := by
            funext t; simp [γ, w0, Cn.e]
          change W6.ord (fun t : ℂ => γ t 2) = 1
          rw [heq]
          simpa using W6.ord_pow 1
        apply le_antisymm
        · exact le_trans (iInf_le _ (2 : Fin 3)) (by rw [h2])
        · refine le_iInf fun i => ?_
          fin_cases i
          · change 1 ≤ W6.ordScalar (fun t : ℂ => γ t 0)
            rw [h0]; exact le_top
          · change 1 ≤ W6.ordScalar (fun t : ℂ => γ t 1)
            rw [h1]; exact le_top
          · change 1 ≤ W6.ordScalar (fun t : ℂ => γ t 2)
            rw [h2]
      have hcomp_eq : cplx r ∘ γ = fun t : ℂ => t ^ 3 * starRingEnd ℂ t ^ 3 := by
        funext t
        have h0 : γ t 0 = 0 := by
          have hne : ¬ ((0 : Fin 3) = (2 : Fin 3)) := by decide
          simp [γ, w0, Cn.e, hne]
        have h1 : γ t 1 = 0 := by
          have hne : ¬ ((1 : Fin 3) = (2 : Fin 3)) := by decide
          simp [γ, w0, Cn.e, hne]
        have h2 : γ t 2 = t := by simp [γ, w0, Cn.e]
        simp only [Function.comp_apply, cplx_apply, r, h0, h1, h2, Complex.zero_re, mul_zero,
          norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
        have hsq : ((‖t‖ ^ 6 : ℝ) : ℂ) = (t ^ 3) * starRingEnd ℂ (t ^ 3) := by
          rw [Complex.mul_conj', norm_pow]
          push_cast
          ring
        simpa [map_pow] using hsq
      have hord_comp_ge : (6 : ℕ∞) ≤ W6.ord (cplx r ∘ γ) := by
        have hsm : SmoothNear (cplx r ∘ γ) 0 := by
          rw [hcomp_eq]
          have hcd : ContDiff ℝ ∞ (fun t : ℂ => t ^ 3 * starRingEnd ℂ t ^ 3) :=
            (contDiff_id.pow 3).mul ((Complex.conjCLE.toContinuousLinearMap.contDiff).pow 3)
          exact SmoothNear.of_contDiff hcd 0
        refine (W6.ordProps.1 hsm 6).mpr ?_
        refine ⟨1, 1, one_pos, one_pos, fun t _ => ?_⟩
        rw [hcomp_eq, one_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj]
        ring_nf
        exact le_rfl
      have hord_comp_le : W6.ord (cplx r ∘ γ) ≤ 6 := by
        let α : Fin 1 → ℕ := Pi.single 0 3
        let P : Poly (Fin 1) := Poly.z (0 : Fin 1) ^ 3 * Poly.zbar (0 : Fin 1) ^ 3
        have hP : P = Poly.zmono α α := Catlin.Cited.polyCoeff_z_pow_mul_zbar_pow 0 3 3
        have hwirt_ne : wirt α α (Poly.toFn P) 0 ≠ 0 := by
          rw [hP, Catlin.Cited.polyCoeff_wirt_zmono_zero]
          split_ifs with hcond
          · have hf0 : (midxFact α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (midxFact_pos α).ne'
            exact mul_ne_zero hf0 hf0
          · exact False.elim (hcond ⟨rfl, rfl⟩)
        have htoFn : Poly.toFn P = fun z : Cn 1 => (cplx r ∘ γ) (z 0) := by
          funext z
          rw [hcomp_eq]
          simp [P, Poly.toFn, Poly.zeval, Poly.z, Poly.zbar]
        have hwirt_eq : wirt α α (Poly.toFn P) 0 =
            (dzDir (1 : ℂ))^[3] ((dzbarDir (1 : ℂ))^[3] (cplx r ∘ γ)) 0 := by
          rw [htoFn]
          change ((dz (0 : Fin 1))^[α 0] ((dzbar (0 : Fin 1))^[α 0] (fun z : Cn 1 => (cplx r ∘ γ) (z 0)))) 0 = _
          have hbar_fun : (dzbar (0 : Fin 1))^[α 0] (fun z : Cn 1 => (cplx r ∘ γ) (z 0)) =
              fun z : Cn 1 => (dzbarDir (1 : ℂ))^[α 0] (cplx r ∘ γ) (z 0) :=
            funext fun z => iterate_dzbar_cn1_comp (α 0) (cplx r ∘ γ) z
          rw [hbar_fun, iterate_dz_cn1_comp]
          simp [α]
        have hne_33 : (dzDir (1 : ℂ))^[3] ((dzbarDir (1 : ℂ))^[3] (cplx r ∘ γ)) 0 ≠ 0 := by
          rwa [← hwirt_eq]
        rw [W6.ord_complex_eq]
        exact (W6.ordScalar_le_of_ne_zero hne_33).trans (by simp)
      have hord_comp : W6.ord (cplx r ∘ γ) = 6 := le_antisymm hord_comp_le hord_comp_ge
      have hbr_eq : W6.branchContactRatio (cplx r) γ = 6 := by
        unfold W6.branchContactRatio
        rw [hord_comp, hord_γ]
        simp
      rw [← hbr_eq]
      exact hbr_le.trans (hV_eq ▸ hV_le)
    have hr_eq : Dq r (0 : Cn 3) 1 = 6 := le_antisymm step11 hge
    have hϱ_ev : ϱ =ᶠ[nhds (0 : Cn 3)] r :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun ζ hζ => step3.1 hζ
    have hϱ_eq : Dq ϱ (0 : Cn 3) 1 = 6 := by
      rw [Dq_congr_of_eventuallyEq hϱ_ev 1, hr_eq]
    exact ⟨hr_eq, hϱ_eq⟩
  have step13 :
      W7a.T0 ϱ (0 : Cn 3) 1 = 19 ∧
      W7a.T ϱ (0 : Cn 3) 1 = 22 ∧
      ∀ S : standing 3,
        S.q = 1 → S.z₀ = 0 → (S.r = ϱ ∨ S.r = r) →
        S.T₀ = 19 ∧ S.T = 22 ∧ S.d = 3 := by
    have hT0_eval : ∀ r' : Cn 3 → ℝ, Dq r' (0 : Cn 3) 1 = 6 → W7a.T0 r' (0 : Cn 3) 1 = 19 := by
      intro r' hr'
      rw [W7a.T0_eq, W7a.T0OfD_eq, W7a.TPrimeOfD_eq, hr']
      norm_num
    have hT0_ϱ : W7a.T0 ϱ (0 : Cn 3) 1 = 19 := hT0_eval ϱ step12.2
    have hT_ϱ : W7a.T ϱ (0 : Cn 3) 1 = 22 := by
      rw [W7a.T_eq_add, hT0_ϱ]
    refine ⟨hT0_ϱ, hT_ϱ, fun S hq hz hr => ?_⟩
    have hST0 : S.T₀ = 19 := by
      unfold standing.T₀
      rw [hq, hz]
      rcases hr with h | h <;> rw [h]
      · exact hT0_ϱ
      · exact hT0_eval r step12.1
    have hST : S.T = 22 := by
      rw [S.T_eq, hST0]
    have hSd : S.d = 3 := by
      unfold standing.d
      rw [hq]
    exact ⟨hST0, hST, hSd⟩
  refine ⟨⟨step5.1, step5.2.1, step4, step5.2.2.1, step5.2.2.2.1, step5.2.2.2.2.1,
      step3.1, step5.2.2.2.2.2, step6.1, step6.2.1, step6.2.2.1, step6.2.2.2⟩,
    ⟨step12.2, step12.1, step13.1, step13.2.1, step13.2.2⟩⟩

end Catlin.C87.W7b

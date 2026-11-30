import Mathlib
import Catlin.Standard.AnalyticGeometry.FiniteMapImage
import Catlin.Standard.AnalyticGeometry.AnalyticCover
import Catlin.Standard.AnalyticGeometry.AnalyticGerms
import Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassDiv

/-!
# Catlin.Standard.AnalyticGeometry.Remmert.LocalFibreSplit

Topological proper-projection tube lemmas, zero-translation invariance, and local disjoint fibre
splitting for proper finite projections `projFirst q : X → U'` (analytic core of
`Catlin.Cited.finiteMapImage_core_remmert`).

Supporting infrastructure for `pf-p10-remmert-split` and `RemmertImageAnalytic`.

## Main declarations

* `isCompact_inter_preimage_diff_open`, `isOpen_diff_projFirst_image_of_proper`:
  relative closedness of proper projection images.
* `exists_polydisc_preimage_subset_of_proper`, `exists_polydisc_zero_preimage_subset_of_proper`:
  tube lemmas shrinking the base polydisc so preimages stay inside open neighbourhoods of the fibre.
* `analytic_proper_translate_zero`: translation of an isolated-fibre analytic piece to `0 ∈ ℂⁿ`.
* `proper_finite_local_split` (target of `pf-p10-remmert-split`): local disjoint clopen splitting
  of `X ∩ π⁻¹(B)` around the finitely many points of `X ∩ π⁻¹({w₀})`.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.FiniteMapImage
open Catlin.Standard.AnalyticGeometry.AnalyticCover

namespace Catlin.Standard.AnalyticGeometry.Remmert.LocalFibreSplit

/-! ### 1. Relative closedness and proper-projection tube lemmas -/

/-- Removing an open set `S` from `X ∩ projFirst q ⁻¹' K` preserves compactness under properness. -/
theorem isCompact_inter_preimage_diff_open {n q : ℕ} {U' : Set (Cn q)} {X S : Set (Cn n)}
    {K : Set (Cn q)}
    (hProp : ∀ L ⊆ U', IsCompact L → IsCompact (X ∩ projFirst q ⁻¹' L))
    (hS : IsOpen S) (hK : IsCompact K) (hKU : K ⊆ U') :
    IsCompact ((X \ S) ∩ projFirst q ⁻¹' K) := by
  have heq : (X \ S) ∩ projFirst q ⁻¹' K = (X ∩ projFirst q ⁻¹' K) \ S := by
    ext z
    exact ⟨fun ⟨⟨hx, hs⟩, hk⟩ => ⟨⟨hx, hk⟩, hs⟩, fun ⟨⟨hx, hk⟩, hs⟩ => ⟨⟨hx, hs⟩, hk⟩⟩
  rw [heq]
  exact (hProp K hKU hK).diff hS

/-- The complement `U' \ projFirst q '' X` of a proper projection image is open in `U'`. -/
theorem isOpen_diff_projFirst_image_of_proper {n q : ℕ} {U' : Set (Cn q)} {X : Set (Cn n)}
    (hU' : IsOpen U')
    (hProp : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K)) :
    IsOpen (U' \ projFirst q '' X) := by
  rw [Metric.isOpen_iff]
  rintro w₀ ⟨hw₀U, hw₀_not⟩
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU' w₀ hw₀U
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hclosed_sub : Metric.closedBall w₀ r₁ ⊆ U' :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  let C : Set (Cn q) := projFirst q '' (X ∩ projFirst q ⁻¹' Metric.closedBall w₀ r₁)
  have hC_cpt : IsCompact C :=
    (hProp _ hclosed_sub (isCompact_closedBall w₀ r₁)).image (projFirst q).continuous
  have hw₀C : w₀ ∉ C := by
    rintro ⟨z, ⟨hzX, _⟩, hzw⟩
    exact hw₀_not ⟨z, hzX, hzw⟩
  have hN_open : IsOpen (Metric.ball w₀ r₁ \ C) := Metric.isOpen_ball.sdiff hC_cpt.isClosed
  obtain ⟨δ, hδ, hball_δ⟩ :=
    Metric.isOpen_iff.mp hN_open w₀ ⟨Metric.mem_ball_self hr₁, hw₀C⟩
  refine ⟨δ, hδ, ?_⟩
  intro w hw
  have hwN : w ∈ Metric.ball w₀ r₁ \ C := hball_δ hw
  refine ⟨hclosed_sub (Metric.ball_subset_closedBall hwN.1), ?_⟩
  rintro ⟨z, hzX, rfl⟩
  exact hwN.2 ⟨z, ⟨hzX, Metric.ball_subset_closedBall hwN.1⟩, rfl⟩

/-- Tube lemma around `w₀ ∈ U'`: if the fibre `X ∩ projFirst q ⁻¹' {w₀}` lies in open `S`, then
`X ∩ projFirst q ⁻¹' (w₀ + polydisc r') ⊆ S` for some positive radii `r'`. -/
theorem exists_polydisc_preimage_subset_of_proper {n q : ℕ} {U' : Set (Cn q)} {X S : Set (Cn n)}
    (hU' : IsOpen U')
    (hProp : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hS : IsOpen S) {w₀ : Cn q} (hw₀ : w₀ ∈ U')
    (hFib : X ∩ projFirst q ⁻¹' {w₀} ⊆ S) :
    ∃ r' : Fin q → ℝ, (∀ i : Fin q, 0 < r' i) ∧
      (fun w : Cn q => w - w₀) ⁻¹' polydisc r' ⊆ U' ∧
      X ∩ projFirst q ⁻¹' ((fun w : Cn q => w - w₀) ⁻¹' polydisc r') ⊆ S := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hU' w₀ hw₀
  let r₁ : ℝ := r₀ / 2
  have hr₁ : 0 < r₁ := half_pos hr₀
  have hclosed_sub : Metric.closedBall w₀ r₁ ⊆ U' :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  let C : Set (Cn q) := projFirst q '' ((X \ S) ∩ projFirst q ⁻¹' Metric.closedBall w₀ r₁)
  have hC_cpt : IsCompact C :=
    (isCompact_inter_preimage_diff_open hProp hS (isCompact_closedBall w₀ r₁) hclosed_sub).image
      (projFirst q).continuous
  have hw₀C : w₀ ∉ C := by
    rintro ⟨z, ⟨⟨hzX, hzS⟩, _⟩, hzw⟩
    exact hzS (hFib ⟨hzX, hzw⟩)
  have hN_open : IsOpen (Metric.ball w₀ r₁ \ C) := Metric.isOpen_ball.sdiff hC_cpt.isClosed
  obtain ⟨δ, hδ, hball_δ⟩ :=
    Metric.isOpen_iff.mp hN_open w₀ ⟨Metric.mem_ball_self hr₁, hw₀C⟩
  let r' : Fin q → ℝ := fun _ => δ / (q + 1 : ℝ)
  have hr' : ∀ i : Fin q, 0 < r' i := fun _ => by positivity
  have hpoly_ball : (fun w : Cn q => w - w₀) ⁻¹' polydisc r' ⊆ Metric.ball w₀ δ := by
    intro w hw
    have h0 : w - w₀ ∈ Metric.ball (0 : Cn q) δ :=
      polydisc_subset_ball_uniform hδ hw
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at h0
    exact h0
  have hpoly_N : (fun w : Cn q => w - w₀) ⁻¹' polydisc r' ⊆ Metric.ball w₀ r₁ \ C :=
    hpoly_ball.trans hball_δ
  refine ⟨r', hr', ?_, ?_⟩
  · intro w hw
    exact hclosed_sub (Metric.ball_subset_closedBall (hpoly_N hw).1)
  · rintro z ⟨hzX, hzp⟩
    have hzN := hpoly_N hzp
    by_contra hzS
    exact hzN.2 ⟨z, ⟨⟨hzX, hzS⟩, Metric.ball_subset_closedBall hzN.1⟩, rfl⟩

/-- Zero-centered tube lemma: shrinks a base polydisc `polydisc r'₀` to `polydisc r'` (`r' ≤ r'₀`)
so `X ∩ projFirst q ⁻¹' polydisc r' ⊆ S`. -/
theorem exists_polydisc_zero_preimage_subset_of_proper {n q : ℕ}
    {r'₀ : Fin q → ℝ} (hr'₀ : ∀ i : Fin q, 0 < r'₀ i)
    {X S : Set (Cn n)}
    (hProp : ∀ K ⊆ polydisc r'₀, IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hS : IsOpen S) (hFib : X ∩ projFirst q ⁻¹' {(0 : Cn q)} ⊆ S) :
    ∃ r' : Fin q → ℝ, (∀ i : Fin q, 0 < r' i) ∧ (∀ i : Fin q, r' i ≤ r'₀ i) ∧
      X ∩ projFirst q ⁻¹' polydisc r' ⊆ S := by
  obtain ⟨r₁, hr₁, _, hsub⟩ :=
    exists_polydisc_preimage_subset_of_proper (isOpen_polydisc r'₀) hProp hS
      (zero_mem_polydisc hr'₀) hFib
  let r' : Fin q → ℝ := fun i => min (r₁ i) (r'₀ i)
  refine ⟨r', fun i => lt_min (hr₁ i) (hr'₀ i), fun i => min_le_right _ _, ?_⟩
  rintro z ⟨hzX, hzp⟩
  refine hsub ⟨hzX, ?_⟩
  show projFirst q z - 0 ∈ polydisc r₁
  rw [sub_zero]
  intro i
  exact lt_of_lt_of_le (hzp i) (min_le_left _ _)

/-! ### 2. Translation to `0` and local disjoint fibre splitting -/

/-- Translating an isolated-fibre analytic piece `X₀` at `x₀` by `-x₀` preserves analyticity,
properness, finite fibres, and transfers both `X₀` and `projFirst q '' X₀` to `subBase` germs
at `0`. -/
theorem analytic_proper_translate_zero {n q : ℕ} (hqn : q ≤ n)
    {r' : Fin q → ℝ} {r'' : Fin (n - q) → ℝ}
    {X₀ : Set (Cn n)} {x₀ : Cn n}
    (hx₀ : x₀ ∈ X₀)
    (hX₀ : IsAnalyticSet (cylinderSet ((fun w => w - projFirst q x₀) ⁻¹' polydisc r')
      ((fun v => v - projRest q x₀) ⁻¹' polydisc r'')) X₀)
    (hProp₀ : ∀ K ⊆ (fun w => w - projFirst q x₀) ⁻¹' polydisc r',
      IsCompact K → IsCompact (X₀ ∩ projFirst q ⁻¹' K))
    (hFin₀ : ∀ w : Cn q, (X₀ ∩ projFirst q ⁻¹' {w}).Finite)
    (hFib₀ : X₀ ∩ projFirst q ⁻¹' {projFirst q x₀} = {x₀}) :
    let Y : Set (Cn n) := {z : Cn n | x₀ + z ∈ X₀}
    (0 : Cn n) ∈ Y ∧
    IsAnalyticSet (cylinderSet (polydisc r') (polydisc r'')) Y ∧
    (∀ K ⊆ polydisc r', IsCompact K → IsCompact (Y ∩ projFirst q ⁻¹' K)) ∧
    (∀ w : Cn q, (Y ∩ projFirst q ⁻¹' {w}).Finite) ∧
    Y ∩ projFirst q ⁻¹' {(0 : Cn q)} = {(0 : Cn n)} ∧
    (SetGerm.ofSet Y : SetGerm0 n) ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} ∧
    (SetGerm.ofSet Y : SetGerm0 n) = (SetGerm.ofSet X₀ : SetGerm n x₀).subBase ∧
    projFirst q '' Y = (fun w : Cn q => projFirst q x₀ + w) ⁻¹' (projFirst q '' X₀) ∧
    (SetGerm.ofSet (projFirst q '' Y) : SetGerm0 q) =
      (SetGerm.ofSet (projFirst q '' X₀) : SetGerm q (projFirst q x₀)).subBase := by
  let _ := hqn
  dsimp only
  let Y : Set (Cn n) := {z : Cn n | x₀ + z ∈ X₀}
  let B₀ : Set (Cn q) := (fun w => w - projFirst q x₀) ⁻¹' polydisc r'
  let V''₀ : Set (Cn (n - q)) := (fun v => v - projRest q x₀) ⁻¹' polydisc r''
  let U₀ : Set (Cn n) := cylinderSet B₀ V''₀
  let U : Set (Cn n) := cylinderSet (polydisc r') (polydisc r'')
  have hshift_U : ∀ z : Cn n, x₀ + z ∈ U₀ ↔ z ∈ U := by
    intro z
    simp [U₀, U, B₀, V''₀, cylinderSet, map_add]
  have h0Y : (0 : Cn n) ∈ Y := by
    show x₀ + 0 ∈ X₀
    simpa using hx₀
  have hU_open : IsOpen U := isOpen_cylinderSet (isOpen_polydisc r') (isOpen_polydisc r'')
  have hY_sub : Y ⊆ U := by
    intro z hz
    exact (hshift_U z).mp (hX₀.2.1 hz)
  have hY_ana : IsAnalyticSet U Y := by
    refine ⟨hU_open, hY_sub, fun p hp => ?_⟩
    obtain ⟨W₀, hW₀o, hpW₀, hW₀U, k, f, hf, hXW⟩ := hX₀.2.2 (x₀ + p) ((hshift_U p).mpr hp)
    let W : Set (Cn n) := (fun z : Cn n => x₀ + z) ⁻¹' W₀
    have hshift_cont : Continuous (fun z : Cn n => x₀ + z) := continuous_const.add continuous_id
    have hshift_diff : Differentiable ℂ (fun z : Cn n => x₀ + z) :=
      (differentiable_const x₀).add differentiable_id
    have hWo : IsOpen W := hW₀o.preimage hshift_cont
    have hWU : W ⊆ U := fun z hz => (hshift_U z).mp (hW₀U hz)
    refine ⟨W, hWo, hpW₀, hWU, k, fun i z => f i (x₀ + z),
      fun i => (hf i).comp hshift_diff.differentiableOn (fun _ hz => hz), ?_⟩
    ext z
    have hmem : x₀ + z ∈ X₀ ∩ W₀ ↔ x₀ + z ∈ W₀ ∧ ∀ i, f i (x₀ + z) = 0 := by
      simpa using Set.ext_iff.mp hXW (x₀ + z)
    simpa [Y, W] using hmem
  have hY_prop : ∀ K ⊆ polydisc r', IsCompact K → IsCompact (Y ∩ projFirst q ⁻¹' K) := by
    intro K hKU hK
    let K' : Set (Cn q) := (fun w : Cn q => projFirst q x₀ + w) '' K
    have hK'_sub : K' ⊆ B₀ := by
      rintro _ ⟨w, hwK, rfl⟩
      show (projFirst q x₀ + w) - projFirst q x₀ ∈ polydisc r'
      simpa using hKU hwK
    have hK'_cpt : IsCompact K' := hK.image (continuous_const.add continuous_id)
    have hX₀_cpt : IsCompact (X₀ ∩ projFirst q ⁻¹' K') := hProp₀ K' hK'_sub hK'_cpt
    have himg : Y ∩ projFirst q ⁻¹' K =
        (fun x : Cn n => x - x₀) '' (X₀ ∩ projFirst q ⁻¹' K') := by
      ext z
      constructor
      · rintro ⟨hzY, hzK⟩
        refine ⟨x₀ + z, ⟨hzY, ?_⟩, add_sub_cancel_left x₀ z⟩
        refine ⟨projFirst q z, hzK, ?_⟩
        rw [map_add]
      · rintro ⟨x, ⟨hxX, w, hwK, hxw⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · show x₀ + (x - x₀) ∈ X₀
          simpa using hxX
        · show projFirst q (x - x₀) ∈ K
          have hsub_pf : projFirst q (x - x₀) = w := by
            rw [map_sub, ← hxw, add_sub_cancel_left]
          rwa [hsub_pf]
    rw [himg]
    exact hX₀_cpt.image (continuous_id.sub continuous_const)
  have hY_fin : ∀ w : Cn q, (Y ∩ projFirst q ⁻¹' {w}).Finite := by
    intro w
    have hinj : Function.Injective (fun z : Cn n => x₀ + z) := fun a b h => add_left_cancel h
    have hpre : ((fun z : Cn n => x₀ + z) ⁻¹' (X₀ ∩ projFirst q ⁻¹' {projFirst q x₀ + w})).Finite :=
      (hFin₀ (projFirst q x₀ + w)).preimage hinj.injOn
    refine hpre.subset ?_
    rintro z ⟨hzY, hzw⟩
    refine ⟨hzY, ?_⟩
    have hzw' : projFirst q z = w := hzw
    show projFirst q (x₀ + z) = projFirst q x₀ + w
    rw [map_add, hzw']
  have hY_fib0 : Y ∩ projFirst q ⁻¹' {(0 : Cn q)} = {(0 : Cn n)} := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Y]
    constructor
    · rintro ⟨hzX, hzp⟩
      have hmem : x₀ + z ∈ X₀ ∩ projFirst q ⁻¹' {projFirst q x₀} := by
        refine ⟨hzX, ?_⟩
        show projFirst q (x₀ + z) = projFirst q x₀
        rw [map_add, hzp, add_zero]
      rw [hFib₀, Set.mem_singleton_iff] at hmem
      exact add_left_cancel (by simpa using hmem : x₀ + z = x₀ + 0)
    · rintro rfl
      refine ⟨?_, map_zero _⟩
      simpa using hx₀
  have hY_lq : (SetGerm.ofSet Y : SetGerm0 n) ⊓ SetGerm.ofSet (coordKernelLq n q : Set (Cn n)) =
      SetGerm.ofSet {(0 : Cn n)} := by
    have hker : (coordKernelLq n q : Set (Cn n)) = projFirst q ⁻¹' {(0 : Cn q)} := by
      ext z
      rfl
    rw [← SetGerm.ofSet_inter, hker, hY_fib0]
  have hY_subBase : (SetGerm.ofSet Y : SetGerm0 n) = (SetGerm.ofSet X₀ : SetGerm n x₀).subBase := by
    rw [SetGerm.subBase_ofSet]
  have himg_eq : projFirst q '' Y =
      (fun w : Cn q => projFirst q x₀ + w) ⁻¹' (projFirst q '' X₀) := by
    ext w
    constructor
    · rintro ⟨z, hzY, rfl⟩
      exact ⟨x₀ + z, hzY, map_add _ _ _⟩
    · rintro ⟨x, hxX, hxw⟩
      refine ⟨x - x₀, ?_, ?_⟩
      · show x₀ + (x - x₀) ∈ X₀
        simpa using hxX
      · rw [map_sub, hxw, add_sub_cancel_left]
  have himg_subBase : (SetGerm.ofSet (projFirst q '' Y) : SetGerm0 q) =
      (SetGerm.ofSet (projFirst q '' X₀) : SetGerm q (projFirst q x₀)).subBase := by
    rw [himg_eq, SetGerm.subBase_ofSet]
    rfl
  exact ⟨h0Y, hY_ana, hY_prop, hY_fin, hY_fib0, hY_lq, hY_subBase, himg_eq, himg_subBase⟩

private lemma exists_pos_le_fin {k : ℕ} (f : Fin k → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ c > 0, ∀ i, c ≤ f i := by
  induction k with
  | zero => exact ⟨1, one_pos, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨c, hc, hcle⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    refine ⟨min c (f 0), lt_min hc (hf 0), fun i => Fin.cases (min_le_right _ _) ?_ i⟩
    exact fun j => (min_le_left _ _).trans (hcle j)

/-- Local disjoint fibre splitting (`pf-p10-remmert-split` target): around any `w₀ ∈ U'`, the
preimage `X ∩ projFirst q ⁻¹' B` over a small polydisc `B` around `w₀` splits into pairwise
disjoint analytic pieces `Xloc a` around the finitely many fibre points `x a`, each proper over
`B` with singleton central fibre `{x a}`. -/
theorem proper_finite_local_split {n q : ℕ} (hqn : q ≤ n)
    {U' : Set (Cn q)} {U'' : Set (Cn (n - q))} {X : Set (Cn n)}
    (hU' : IsOpen U') (hU'' : IsOpen U'')
    (hX : IsAnalyticSet {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} X)
    (hProp : ∀ K ⊆ U', IsCompact K → IsCompact (X ∩ projFirst q ⁻¹' K))
    (hFin : ∀ w : Cn q, (X ∩ projFirst q ⁻¹' {w}).Finite)
    {w₀ : Cn q} (hw₀ : w₀ ∈ U') :
    ∃ (r' : Fin q → ℝ) (m : ℕ) (x : Fin m → Cn n) (r'' : Fin m → Fin (n - q) → ℝ),
      (∀ i : Fin q, 0 < r' i) ∧
      (∀ a : Fin m, ∀ j : Fin (n - q), 0 < r'' a j) ∧
      Function.Injective x ∧
      Set.range x = X ∩ projFirst q ⁻¹' {w₀} ∧
      let B : Set (Cn q) := (fun w => w - w₀) ⁻¹' polydisc r'
      let V'' : Fin m → Set (Cn (n - q)) :=
        fun a => (fun v => v - projRest q (x a)) ⁻¹' polydisc (r'' a)
      let W : Fin m → Set (Cn n) := fun a => cylinderSet B (V'' a)
      let Xloc : Fin m → Set (Cn n) := fun a => X ∩ W a
      B ⊆ U' ∧
      (∀ a : Fin m, V'' a ⊆ U'') ∧
      Pairwise (fun a b : Fin m => Disjoint (V'' a) (V'' b)) ∧
      X ∩ projFirst q ⁻¹' B = ⋃ a : Fin m, Xloc a ∧
      (projFirst q '' X) ∩ B = ⋃ a : Fin m, projFirst q '' Xloc a ∧
      (∀ a : Fin m,
        IsAnalyticSet (W a) (Xloc a) ∧
        Xloc a ∩ projFirst q ⁻¹' {w₀} = {x a} ∧
        (∀ K ⊆ B, IsCompact K → IsCompact (Xloc a ∩ projFirst q ⁻¹' K)) ∧
        (∀ w : Cn q, (Xloc a ∩ projFirst q ⁻¹' {w}).Finite)) := by
  let _ := hqn
  let F : Finset (Cn n) := (hFin w₀).toFinset
  let m : ℕ := F.card
  let e : F ≃ Fin m := F.equivFin
  let x : Fin m → Cn n := fun a => (e.symm a).1
  have hx_inj : Function.Injective x := Subtype.coe_injective.comp e.symm.injective
  have hx_mem : ∀ a : Fin m, x a ∈ X ∩ projFirst q ⁻¹' {w₀} := fun a =>
    (hFin w₀).mem_toFinset.mp (e.symm a).2
  have hx_range : Set.range x = X ∩ projFirst q ⁻¹' {w₀} := by
    ext z
    constructor
    · rintro ⟨a, rfl⟩
      exact hx_mem a
    · intro hz
      refine ⟨e ⟨z, (hFin w₀).mem_toFinset.mpr hz⟩, ?_⟩
      simp [x]
  have hx_U'' : ∀ a : Fin m, projRest q (x a) ∈ U'' := fun a =>
    (hX.2.1 (hx_mem a).1).2
  have hball_U''_ex : ∀ a : Fin m, ∃ ε > 0, Metric.ball (projRest q (x a)) ε ⊆ U'' := fun a =>
    Metric.isOpen_iff.mp hU'' (projRest q (x a)) (hx_U'' a)
  choose ε hε_pos hε_ball using hball_U''_ex
  let d_pair : Fin m → Fin m → ℝ := fun a b =>
    if a = b then 1 else dist (projRest q (x a)) (projRest q (x b)) / 2
  have hd_pos : ∀ a b : Fin m, 0 < d_pair a b := by
    intro a b
    dsimp only [d_pair]
    split_ifs with hab
    · exact one_pos
    · have hrest_ne : projRest q (x a) ≠ projRest q (x b) := by
        intro heq
        apply hab
        apply hx_inj
        rw [← combineCoords_proj (q := q) (x a), ← combineCoords_proj (q := q) (x b)]
        have hpf : projFirst q (x a) = projFirst q (x b) :=
          ((hx_mem a).2).trans ((hx_mem b).2).symm
        rw [hpf, heq]
      exact half_pos (dist_pos.mpr hrest_ne)
  have hδ_ex : ∀ a : Fin m, ∃ δ > 0, δ ≤ ε a ∧ ∀ b : Fin m, δ ≤ d_pair a b := by
    intro a
    obtain ⟨c, hc, hcle⟩ := exists_pos_le_fin (d_pair a) (hd_pos a)
    exact ⟨min (ε a) c, lt_min (hε_pos a) hc, min_le_left _ _, fun b => (min_le_right _ _).trans (hcle b)⟩
  choose δ hδ_pos hδ_ε hδ_pair using hδ_ex
  let r'' : Fin m → Fin (n - q) → ℝ := fun a _ => δ a / ((n - q : ℕ) + 1 : ℝ)
  have hr''_pos : ∀ a : Fin m, ∀ j : Fin (n - q), 0 < r'' a j := fun a _ => by
    have := hδ_pos a
    positivity
  let V'' : Fin m → Set (Cn (n - q)) :=
    fun a => (fun v => v - projRest q (x a)) ⁻¹' polydisc (r'' a)
  have hV''_open : ∀ a : Fin m, IsOpen (V'' a) := fun a =>
    (isOpen_polydisc (r'' a)).preimage (continuous_id.sub continuous_const)
  have hV''_ball : ∀ a : Fin m, V'' a ⊆ Metric.ball (projRest q (x a)) (δ a) := by
    intro a v hv
    have h0 : v - projRest q (x a) ∈ Metric.ball (0 : Cn (n - q)) (δ a) :=
      polydisc_subset_ball_uniform (hδ_pos a) hv
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm] at h0
    exact h0
  have hV''_sub : ∀ a : Fin m, V'' a ⊆ U'' := fun a =>
    (hV''_ball a).trans ((Metric.ball_subset_ball (hδ_ε a)).trans (hε_ball a))
  have hV''_disj : Pairwise (fun a b : Fin m => Disjoint (V'' a) (V'' b)) := by
    intro a b hab
    rw [Set.disjoint_left]
    intro v hva hvb
    have ha_lt : dist v (projRest q (x a)) < δ a := hV''_ball a hva
    have hb_lt : dist v (projRest q (x b)) < δ b := hV''_ball b hvb
    have hδa_le : δ a ≤ dist (projRest q (x a)) (projRest q (x b)) / 2 := by
      have h1 : δ a ≤ d_pair a b := hδ_pair a b
      dsimp only [d_pair] at h1
      split_ifs at h1 with h
      · exact absurd h hab
      · exact h1
    have hδb_le : δ b ≤ dist (projRest q (x a)) (projRest q (x b)) / 2 := by
      have h1 : δ b ≤ d_pair b a := hδ_pair b a
      dsimp only [d_pair] at h1
      split_ifs at h1 with h
      · exact absurd h.symm hab
      · rwa [dist_comm] at h1
    have htri := dist_triangle (projRest q (x a)) v (projRest q (x b))
    rw [dist_comm (projRest q (x a)) v] at htri
    linarith
  let S : Set (Cn n) := ⋃ a : Fin m, cylinderSet U' (V'' a)
  have hS_open : IsOpen S :=
    isOpen_iUnion fun a => isOpen_cylinderSet hU' (hV''_open a)
  have hFib_S : X ∩ projFirst q ⁻¹' {w₀} ⊆ S := by
    intro z hz
    rw [← hx_range] at hz
    obtain ⟨a, rfl⟩ := hz
    refine Set.mem_iUnion.mpr ⟨a, ?_⟩
    refine ⟨?_, ?_⟩
    · have : projFirst q (x a) = w₀ := (hx_mem a).2
      rwa [this]
    · show projRest q (x a) - projRest q (x a) ∈ polydisc (r'' a)
      rw [sub_self]
      exact zero_mem_polydisc (hr''_pos a)
  obtain ⟨r', hr'_pos, hB_sub, hpre_S⟩ :=
    exists_polydisc_preimage_subset_of_proper hU' hProp hS_open hw₀ hFib_S
  let B : Set (Cn q) := (fun w => w - w₀) ⁻¹' polydisc r'
  let W : Fin m → Set (Cn n) := fun a => cylinderSet B (V'' a)
  let Xloc : Fin m → Set (Cn n) := fun a => X ∩ W a
  have hB_open : IsOpen B := (isOpen_polydisc r').preimage (continuous_id.sub continuous_const)
  have hW_open : ∀ a : Fin m, IsOpen (W a) := fun a => isOpen_cylinderSet hB_open (hV''_open a)
  have hW_sub : ∀ a : Fin m, W a ⊆ {z : Cn n | projFirst q z ∈ U' ∧ projRest q z ∈ U''} :=
    fun a z hz => ⟨hB_sub hz.1, hV''_sub a hz.2⟩
  have hsplit_X : X ∩ projFirst q ⁻¹' B = ⋃ a : Fin m, Xloc a := by
    ext z
    constructor
    · rintro ⟨hzX, hzB⟩
      obtain ⟨a, hza⟩ := Set.mem_iUnion.mp (hpre_S ⟨hzX, hzB⟩)
      exact Set.mem_iUnion.mpr ⟨a, hzX, hzB, hza.2⟩
    · intro hz
      obtain ⟨a, hzX, hzB, _⟩ := Set.mem_iUnion.mp hz
      exact ⟨hzX, hzB⟩
  have hsplit_img : (projFirst q '' X) ∩ B = ⋃ a : Fin m, projFirst q '' Xloc a := by
    rw [← Set.image_inter_preimage, hsplit_X, Set.image_iUnion]
  refine ⟨r', m, x, r'', hr'_pos, hr''_pos, hx_inj, hx_range,
    hB_sub, hV''_sub, hV''_disj, hsplit_X, hsplit_img, fun a => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact hX.mono_open (hW_open a) (hW_sub a)
  · ext z
    constructor
    · rintro ⟨⟨hzX, _, hzVa⟩, hzw₀⟩
      have hz_range : z ∈ Set.range x := hx_range ▸ ⟨hzX, hzw₀⟩
      obtain ⟨b, rfl⟩ := hz_range
      have hzVb : projRest q (x b) ∈ V'' b := by
        show projRest q (x b) - projRest q (x b) ∈ polydisc (r'' b)
        rw [sub_self]
        exact zero_mem_polydisc (hr''_pos b)
      have hab : a = b := by
        by_contra hne
        exact (Set.disjoint_left.mp (hV''_disj hne)) hzVa hzVb
      subst hab
      rfl
    · rintro rfl
      refine ⟨⟨(hx_mem a).1, ?_, ?_⟩, (hx_mem a).2⟩
      · show projFirst q (x a) - w₀ ∈ polydisc r'
        rw [show projFirst q (x a) = w₀ from (hx_mem a).2, sub_self]
        exact zero_mem_polydisc hr'_pos
      · show projRest q (x a) - projRest q (x a) ∈ polydisc (r'' a)
        rw [sub_self]
        exact zero_mem_polydisc (hr''_pos a)
  · intro K hKB hK
    have hK_cpt : IsCompact (X ∩ projFirst q ⁻¹' K) := hProp K (hKB.trans hB_sub) hK
    let S_other : Set (Cn n) := ⋃ b : {b : Fin m // b ≠ a}, W b.1
    have hS_other_open : IsOpen S_other := isOpen_iUnion fun b => hW_open b.1
    have heq : Xloc a ∩ projFirst q ⁻¹' K = (X ∩ projFirst q ⁻¹' K) \ S_other := by
      ext z
      constructor
      · rintro ⟨⟨hzX, _, hzVa⟩, hzK⟩
        refine ⟨⟨hzX, hzK⟩, ?_⟩
        intro hmem
        obtain ⟨⟨b, hba⟩, _, hzVb⟩ := Set.mem_iUnion.mp hmem
        exact (Set.disjoint_left.mp (hV''_disj hba.symm)) hzVa hzVb
      · rintro ⟨⟨hzX, hzK⟩, hnot⟩
        have hzB : projFirst q z ∈ B := hKB hzK
        have hmem_union : z ∈ ⋃ b : Fin m, Xloc b := hsplit_X ▸ ⟨hzX, hzB⟩
        obtain ⟨b, hzXb⟩ := Set.mem_iUnion.mp hmem_union
        by_cases hba : b = a
        · subst hba
          exact ⟨hzXb, hzK⟩
        · exact absurd (Set.mem_iUnion.mpr ⟨⟨b, hba⟩, hzXb.2⟩) hnot
    rw [heq]
    exact hK_cpt.diff hS_other_open
  · intro w
    exact (hFin w).subset (Set.inter_subset_inter_left _ Set.inter_subset_left)

end Catlin.Standard.AnalyticGeometry.Remmert.LocalFibreSplit

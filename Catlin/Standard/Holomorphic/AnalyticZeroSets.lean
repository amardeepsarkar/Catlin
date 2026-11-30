import Mathlib
import Catlin.Standard.Holomorphic.CauchyEstimates
import Catlin.Standard.Holomorphic.WirtingerChainParam

/-!
# Catlin.Standard.Holomorphic.AnalyticZeroSets

Supporting library proofs for `found:analytic-zero-sets` (`Catlin.Cited.analyticZeroSets`):

1. **Real-analytic zero sets (`RealAnalyticZeroSets`):** For any connected open subset `D` of a
   real normed space `E` and any non-identically-zero real-analytic map `u : E → F` on `D`, the
   zero locus `{x ∈ D | u x = 0}` is closed and nowhere dense in `D` (and nowhere dense in `E`),
   and its complement `D \ {x ∈ D | u x = 0}` is open and dense in `D`.
2. **Holomorphic identity principle & multivariable analyticity
   (`HolomorphicIdentityAndAnalyticity`):**
   - 1D-slice identity principle for `DifferentiableOn ℂ g U` in arbitrary complex normed spaces;
   - Multivariable `DifferentiableOn ℂ g U → AnalyticOnNhd ℂ g U` on open subsets of `Cn q` and
     arbitrary finite-dimensional complex normed spaces (via `holoHomogPoly` and
     `norm_wirt_le_of_openPolydisc` from `CauchyEstimates.lean`);
   - Real-analyticity (`AnalyticOnNhd ℝ`) of holomorphic maps, complex conjugates, real/imaginary
     parts, and norm-squared `‖g ·‖^2`, plus joint/parametric `iteratedDeriv` holomorphy.
3. **Connectedness of complements of locally holomorphic zero sets
   (`HolomorphicZeroSetComplement`):** If `D` is connected and open in a complex normed space `E`
   and `Z ⊆ D` is relatively closed and locally contained in the zero set of a non-identically-zero
   holomorphic function on a connected open neighborhood, then `D \ Z` is open, dense in `D`, and
   connected (`IsConnected`), together with global-holomorphic and `MvPolynomial` specializations.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal NNReal Topology
open Catlin

namespace Catlin.Standard.Holomorphic

/-! ### 1. Real-analytic zero sets -/

section RealAnalyticZeroSets

/-- The zero locus `{x : D | u x.1 = 0}` in the subtype `D` of an `AnalyticOnNhd ℝ u D` map is
closed in `D`. -/
theorem analyticOnNhd_zero_set_isClosed_sub {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} {u : E → F} (hu : AnalyticOnNhd ℝ u D) :
    IsClosed ({x : D | u x.1 = 0} : Set D) := by
  have hcont : Continuous (fun x : D => u x.1) :=
    continuousOn_iff_continuous_domRestrict.mp hu.continuousOn
  exact isClosed_singleton.preimage hcont

/-- If `D` is open and preconnected in a real normed space and `u : E → F` is real-analytic on
`D` and not identically zero on `D`, then `{x : D | u x.1 = 0}` has empty interior in `D`. -/
theorem analyticOnNhd_zero_set_interior_eq_empty {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {u : E → F} (hu : AnalyticOnNhd ℝ u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    interior ({x : D | u x.1 = 0} : Set D) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x₀, hx₀D⟩ hx₀int
  obtain ⟨V, hVsub, hVo, hx₀V⟩ := mem_interior.mp hx₀int
  have hVo_amb : IsOpen (Subtype.val '' V) := hDo.isOpenMap_subtype_val V hVo
  have hx₀_amb : x₀ ∈ Subtype.val '' V := ⟨⟨x₀, hx₀D⟩, hx₀V, rfl⟩
  have hev : u =ᶠ[𝓝 x₀] 0 := by
    refine Filter.eventually_of_mem (hVo_amb.mem_nhds hx₀_amb) ?_
    rintro y ⟨⟨y, hyD⟩, hyV, rfl⟩
    exact hVsub hyV
  have hzero := hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero hDc hx₀D hev
  obtain ⟨x₁, hx₁D, hx₁ne⟩ := hne
  exact hx₁ne (hzero hx₁D)

/-- Real-analytic zero set in `D`: closed and nowhere dense in the subtype topology of `D`. -/
theorem analyticOnNhd_zero_set_closed_nowhereDense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {u : E → F} (hu : AnalyticOnNhd ℝ u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    let Z_sub : Set D := {x : D | u x.1 = 0}
    IsClosed Z_sub ∧ IsNowhereDense Z_sub := by
  have hcl : IsClosed ({x : D | u x.1 = 0} : Set D) :=
    analyticOnNhd_zero_set_isClosed_sub hu
  refine ⟨hcl, hcl.isNowhereDense_iff.mpr ?_⟩
  exact analyticOnNhd_zero_set_interior_eq_empty hDo hDc hu hne

/-- The ambient set `{x ∈ D | u x = 0}` is nowhere dense in `E`. -/
theorem analyticOnNhd_zero_set_isNowhereDense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {u : E → F} (hu : AnalyticOnNhd ℝ u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    IsNowhereDense {x ∈ D | u x = 0} := by
  have hnd := (analyticOnNhd_zero_set_closed_nowhereDense hDo hDc hu hne).2
  have himg : (Subtype.val '' ({x : D | u x.1 = 0} : Set D)) = {x ∈ D | u x = 0} := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
    tauto
  rw [← himg]
  exact Topology.IsInducing.subtypeVal.isNowhereDense_image hnd

/-- The nonvanishing locus `D \ {x ∈ D | u x = 0}` of a non-identically-zero real-analytic
function on an open connected set `D` is open and dense in `D`. -/
theorem analyticOnNhd_compl_zero_set_open_dense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {u : E → F} (hu : AnalyticOnNhd ℝ u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    IsOpen (D \ {x ∈ D | u x = 0}) ∧ D ⊆ closure (D \ {x ∈ D | u x = 0}) := by
  have hcn := analyticOnNhd_zero_set_closed_nowhereDense hDo hDc hu hne
  obtain ⟨hcompOpen, hcompDense⟩ := isClosed_isNowhereDense_iff_compl.mp hcn
  have himg : (Subtype.val '' (({x : D | u x.1 = 0} : Set D)ᶜ)) = D \ {x ∈ D | u x = 0} := by
    ext x
    simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq, Subtype.exists,
      exists_and_right, exists_eq_right, Set.mem_sdiff, not_and]
    constructor
    · rintro ⟨hxD, hxne⟩
      exact ⟨hxD, fun _ => hxne⟩
    · rintro ⟨hxD, hnot⟩
      exact ⟨hxD, hnot hxD⟩
  refine ⟨?_, ?_⟩
  · rw [← himg]
    exact hDo.isOpenMap_subtype_val _ hcompOpen
  · intro z hzD
    have hcl_sub : (⟨z, hzD⟩ : D) ∈ closure (({x : D | u x.1 = 0} : Set D)ᶜ) :=
      hcompDense ⟨z, hzD⟩
    rw [← himg]
    exact image_closure_subset_closure_image continuous_subtype_val ⟨⟨z, hzD⟩, hcl_sub, rfl⟩

/-- `ContDiffOn ℝ ω` (Mathlib analytic smoothness) version of
`analyticOnNhd_zero_set_closed_nowhereDense`. -/
theorem contDiffOn_omega_zero_set_closed_nowhereDense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {u : E → F} (hu : ContDiffOn ℝ ω u D) (hne : ∃ x ∈ D, u x ≠ 0) :
    let Z_sub : Set D := {x : D | u x.1 = 0}
    IsClosed Z_sub ∧ IsNowhereDense Z_sub :=
  analyticOnNhd_zero_set_closed_nowhereDense hDo hDc
    ((hDo.analyticOn_iff_analyticOnNhd).mp hu.analyticOn) hne

end RealAnalyticZeroSets

/-! ### 2. Holomorphic identity principle and multivariable analyticity -/

section HolomorphicIdentityAndAnalyticity

/-- Identity principle for `DifferentiableOn ℂ` on an open preconnected subset of any complex
normed vector space, proved directly via 1D `DifferentiableOn.analyticOnNhd` along complex affine
lines (passing to `UniformSpace.Completion F` so `CompleteSpace F` is not needed). -/
theorem differentiableOn_eqOn_zero_of_isPreconnected_of_eventuallyEq_zero {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U : Set E} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {g : E → F} (hg : DifferentiableOn ℂ g U)
    {z₀ : E} (hz₀ : z₀ ∈ U) (hg0 : g =ᶠ[𝓝 z₀] 0) :
    Set.EqOn g 0 U := by
  let u : Set E := {x | g =ᶠ[𝓝 x] 0}
  suffices hmain : closure u ∩ U ⊆ u by
    have hUu : U ⊆ u :=
      hUc.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds ⟨z₀, hz₀, hg0⟩ hmain
    intro z hz
    exact (hUu hz).eq_of_nhds
  rintro x ⟨hxcl, hxU⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo x hxU
  obtain ⟨w, hwu, hwB⟩ := Metric.mem_closure_iff.mp (by simpa [u] using hxcl) r hr
  have hw_ev : g =ᶠ[𝓝 w] 0 := hwu
  have hzero_ball : ∀ y ∈ Metric.ball x r, g y = 0 := by
    intro y hyB
    let L : ℂ → E := fun ζ => w + ζ • (y - w)
    let Ω : Set ℂ := L ⁻¹' Metric.ball x r
    have hL_diff : Differentiable ℂ L :=
      (differentiable_const w).add (differentiable_id.smul_const (y - w))
    have hΩ_open : IsOpen Ω := Metric.isOpen_ball.preimage hL_diff.continuous
    have hΩ_conv : Convex ℝ Ω := by
      intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
      change L (a • ζ₁ + b • ζ₂) ∈ Metric.ball x r
      have haff : L (a • ζ₁ + b • ζ₂) = a • L ζ₁ + b • L ζ₂ := by
        simp only [L]
        calc w + (a • ζ₁ + b • ζ₂) • (y - w)
            = (a + b) • w + (a • ζ₁ + b • ζ₂) • (y - w) := by rw [hab, one_smul]
          _ = (a • w + b • w) + (a • (ζ₁ • (y - w)) + b • (ζ₂ • (y - w))) := by
              rw [add_smul, add_smul, smul_assoc, smul_assoc]
          _ = a • (w + ζ₁ • (y - w)) + b • (w + ζ₂ • (y - w)) := by
              simp only [smul_add]; abel
      rw [haff]
      exact (convex_ball x r) hζ₁ hζ₂ ha hb hab
    have hΩ_pre : IsPreconnected Ω := hΩ_conv.isPreconnected
    have h0Ω : (0 : ℂ) ∈ Ω := by simpa [Ω, L, dist_comm] using hwB
    have h1Ω : (1 : ℂ) ∈ Ω := by simpa [Ω, L] using hyB
    let F' := UniformSpace.Completion F
    let e : F →L[ℂ] F' := UniformSpace.Completion.toComplL
    have hcomp_diff : DifferentiableOn ℂ (e ∘ g ∘ L) Ω :=
      (e.differentiable.comp_differentiableOn hg).comp hL_diff.differentiableOn
        fun _ hζ => hball hζ
    have hcomp_an : AnalyticOnNhd ℂ (e ∘ g ∘ L) Ω := hcomp_diff.analyticOnNhd hΩ_open
    have hL0 : Filter.Tendsto L (𝓝 (0 : ℂ)) (𝓝 w) := by
      simpa [L] using (hL_diff.continuous.continuousAt (x := (0 : ℂ))).tendsto
    have hcomp_ev : (e ∘ g ∘ L) =ᶠ[𝓝 (0 : ℂ)] 0 := by
      filter_upwards [hL0.eventually hw_ev] with ζ hζ
      simp [hζ]
    have hzeroΩ := hcomp_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_pre h0Ω hcomp_ev
    have he1 : e (g y) = e 0 := by
      simpa [L] using hzeroΩ h1Ω
    exact UniformSpace.Completion.coe_injective F he1
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds x hr) hzero_ball

/-- On an open preconnected set `U` in a complex normed space, a holomorphic function that is not
identically zero on `U` cannot vanish identically on any nonempty open subset `V ⊆ U`. -/
theorem differentiableOn_exists_ne_zero_of_open_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {U V : Set E} (hUo : IsOpen U) (hUc : IsPreconnected U)
    {g : E → F} (hg : DifferentiableOn ℂ g U) (hne : ∃ w ∈ U, g w ≠ 0)
    (hVo : IsOpen V) (hVne : V.Nonempty) (hVU : V ⊆ U) :
    ∃ y ∈ V, g y ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨y₀, hy₀V⟩ := hVne
  have hev : g =ᶠ[𝓝 y₀] 0 := Filter.eventually_of_mem (hVo.mem_nhds hy₀V) h
  have hzero := differentiableOn_eqOn_zero_of_isPreconnected_of_eventuallyEq_zero
    hUo hUc hg (hVU hy₀V) hev
  obtain ⟨w, hwU, hwne⟩ := hne
  exact hwne (hzero hwU)

/-- Zero set of a non-identically-zero holomorphic function on an open connected domain in any
complex normed space is closed and nowhere dense in `D`. -/
theorem differentiableOn_zero_set_closed_nowhereDense {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : Set E} (hDo : IsOpen D) (hDc : IsPreconnected D)
    {g : E → F} (hg : DifferentiableOn ℂ g D) (hne : ∃ x ∈ D, g x ≠ 0) :
    let Z_sub : Set D := {x : D | g x.1 = 0}
    IsClosed Z_sub ∧ IsNowhereDense Z_sub := by
  have hcl : IsClosed ({x : D | g x.1 = 0} : Set D) :=
    isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hg.continuousOn)
  refine ⟨hcl, hcl.isNowhereDense_iff.mpr ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro ⟨x₀, hx₀D⟩ hx₀int
  obtain ⟨V, hVsub, hVo, hx₀V⟩ := mem_interior.mp hx₀int
  have hVo_amb : IsOpen (Subtype.val '' V) := hDo.isOpenMap_subtype_val V hVo
  have hx₀_amb : x₀ ∈ Subtype.val '' V := ⟨⟨x₀, hx₀D⟩, hx₀V, rfl⟩
  have hV_sub_D : Subtype.val '' V ⊆ D := by rintro y ⟨⟨y, hyD⟩, _, rfl⟩; exact hyD
  obtain ⟨y, hyV, hyne⟩ := differentiableOn_exists_ne_zero_of_open_subset
    hDo hDc hg hne hVo_amb ⟨x₀, hx₀_amb⟩ hV_sub_D
  obtain ⟨⟨y, hyD⟩, hyV', rfl⟩ := hyV
  exact hyne (hVsub hyV')

/-! #### Multivariable `DifferentiableOn ℂ → AnalyticOnNhd ℂ` -/

private noncomputable def multiIdxList {q : ℕ} (α : Fin q → ℕ) : List (Fin q) :=
  (List.finRange q).flatMap (fun j => List.replicate (α j) j)

private theorem multiIdxList_length {q : ℕ} (α : Fin q → ℕ) :
    (multiIdxList α).length = midxAbs α := by
  unfold multiIdxList midxAbs
  rw [List.length_flatMap]
  simp only [List.length_replicate]
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

private theorem list_prod_flatMap {α : Type*} (l : List α) (f : α → List ℂ) :
    (l.flatMap f).prod = (l.map (fun a => (f a).prod)).prod := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

private theorem multiIdxList_prod_apply {q : ℕ} (α : Fin q → ℕ) (v : Cn q) :
    ((multiIdxList α).map (fun j => v j)).prod = ∏ j : Fin q, (v j) ^ (α j) := by
  unfold multiIdxList
  rw [List.map_flatMap, list_prod_flatMap]
  simp only [List.map_replicate, List.prod_replicate]
  rw [← Fin.prod_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

private noncomputable def multiIdxCLM {q : ℕ} (α : Fin q → ℕ) (ℓ : ℕ) (hℓ : midxAbs α = ℓ) :
    Cn q [×ℓ]→L[ℂ] ℂ :=
  let e : Fin ℓ ≃ Fin (multiIdxList α).length :=
    finCongr (hℓ.symm.trans (multiIdxList_length α).symm)
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin ℓ) (1 : ℂ)).compContinuousLinearMap
    (fun i => (EuclideanSpace.proj ((multiIdxList α)[e i]) : Cn q →L[ℂ] ℂ))

private theorem finset_prod_norm_le_one {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact le_trans (mul_le_mul_of_nonneg_left hs1 ha0) (by simpa using ha1)

private theorem norm_multiIdxCLM_le {q : ℕ} (α : Fin q → ℕ) (ℓ : ℕ) (hℓ : midxAbs α = ℓ) :
    ‖multiIdxCLM α ℓ hℓ‖ ≤ 1 := by
  unfold multiIdxCLM
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [ContinuousMultilinearMap.norm_mkPiRing, norm_one, one_mul]
  refine finset_prod_norm_le_one _ (fun _ _ => norm_nonneg _) fun i _ => ?_
  exact (EuclideanSpace.proj ((multiIdxList α)[finCongr _ i]) : Cn q →L[ℂ] ℂ).opNorm_le_bound
    zero_le_one fun v => by simpa using PiLp.norm_apply_le v _

private theorem multiIdxCLM_apply_diag {q : ℕ} (α : Fin q → ℕ) (ℓ : ℕ) (hℓ : midxAbs α = ℓ)
    (v : Cn q) :
    multiIdxCLM α ℓ hℓ (fun _ => v) = ∏ j : Fin q, (v j) ^ (α j) := by
  unfold multiIdxCLM
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply, smul_eq_mul, mul_one]
  change (∏ i : Fin ℓ, v ((multiIdxList α)[finCongr (hℓ.symm.trans (multiIdxList_length α).symm) i])) =
      ∏ j : Fin q, (v j) ^ (α j)
  have hprod :
      (∏ i : Fin ℓ, v ((multiIdxList α)[finCongr (hℓ.symm.trans (multiIdxList_length α).symm) i])) =
      ∏ k : Fin (multiIdxList α).length, v ((multiIdxList α)[k]) :=
    Fintype.prod_equiv (finCongr (hℓ.symm.trans (multiIdxList_length α).symm)) _ _ fun _ => rfl
  rw [hprod, ← List.prod_ofFn]
  have hmap : List.ofFn (fun k : Fin (multiIdxList α).length => v ((multiIdxList α)[k])) =
      (multiIdxList α).map (fun j => v j) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2; simp
  rw [hmap, multiIdxList_prod_apply]

private theorem card_midxEq_le {q ℓ : ℕ} :
    (Standard.Calculus.midxEq (Fin q) ℓ).card ≤ (ℓ + 1) ^ q := by
  have hsub : Standard.Calculus.midxEq (Fin q) ℓ ⊆
      Fintype.piFinset (fun _ : Fin q => Finset.range (ℓ + 1)) := by
    intro α hα
    rw [Standard.Calculus.mem_midxEq] at hα
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_range, Nat.lt_succ_iff, ← hα]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Every `ℂ`-differentiable scalar function on an open subset `U ⊆ Cn q` is `ℂ`-analytic at
every point of `U`. -/
theorem differentiableOn_analyticAt_cn {q : ℕ} {U : Set (Cn q)} (hUo : IsOpen U)
    {g : Cn q → ℂ} (hg : DifferentiableOn ℂ g U) {z₀ : Cn q} (hz₀ : z₀ ∈ U) :
    AnalyticAt ℂ g z₀ := by
  have hcont : ContinuousAt g z₀ := hg.continuousOn.continuousAt (hUo.mem_nhds hz₀)
  obtain ⟨R₁, hR₁, hball₁⟩ := Metric.isOpen_iff.mp hUo z₀ hz₀
  have hbound_ev : ∀ᶠ y in 𝓝 z₀, ‖g y‖ < ‖g z₀‖ + 1 :=
    hcont.norm.eventually (gt_mem_nhds (lt_add_one ‖g z₀‖))
  obtain ⟨R₂, hR₂, hbound₂⟩ := Metric.mem_nhds_iff.mp hbound_ev
  set R : ℝ := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hball_U : Metric.ball z₀ R ⊆ U :=
    (Metric.ball_subset_ball (min_le_left R₁ R₂)).trans hball₁
  set A : ℝ := ‖g z₀‖ + 1
  have hA_nn : 0 ≤ A := by positivity
  have hA_bound : ∀ y ∈ Metric.ball z₀ R, ‖g y‖ ≤ A :=
    fun y hy => (hbound₂ (Metric.ball_subset_ball (min_le_right R₁ R₂) hy)).le
  set r : ℝ := R / (4 * ((q : ℝ) + 1))
  have hr_pos : 0 < r := by positivity
  have h2r_pos : 0 < 2 * r := by positivity
  have hpoly_sub : openPolydisc z₀ (fun _ => 2 * r) ⊆ Metric.ball z₀ R := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm]
    have hsum_eq : y - z₀ = ∑ k : Fin q, (y k - z₀ k) • (Cn.e k : Cn q) := by
      apply Cn.ext; intro j
      simp [Finset.sum_apply, Pi.single_apply]
    have hnorm_e : ∀ k : Fin q, ‖(Cn.e k : Cn q)‖ = 1 := fun k => by
      simp [Cn.e, PiLp.norm_single]
    have hle1 : ‖y - z₀‖ ≤ ∑ k : Fin q, ‖y k - z₀ k‖ := by
      calc ‖y - z₀‖
          = ‖∑ k : Fin q, (y k - z₀ k) • (Cn.e k : Cn q)‖ := by rw [hsum_eq]
        _ ≤ ∑ k : Fin q, ‖(y k - z₀ k) • (Cn.e k : Cn q)‖ := norm_sum_le _ _
        _ = ∑ k : Fin q, ‖y k - z₀ k‖ := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [norm_smul, hnorm_e k, mul_one]
    have hlt2 : ∑ k : Fin q, ‖y k - z₀ k‖ ≤ (q : ℝ) * (2 * r) := by
      calc ∑ k : Fin q, ‖y k - z₀ k‖
          ≤ ∑ _k : Fin q, (2 * r) := Finset.sum_le_sum fun k _ => (hy k).le
        _ = (q : ℝ) * (2 * r) := by simp
    have hlt3 : (q : ℝ) * (2 * r) < R := by
      have hq_lt : (q : ℝ) * 2 < 4 * ((q : ℝ) + 1) := by linarith
      calc (q : ℝ) * (2 * r) = ((q : ℝ) * 2) * (R / (4 * ((q : ℝ) + 1))) := by ring
        _ < (4 * ((q : ℝ) + 1)) * (R / (4 * ((q : ℝ) + 1))) :=
            mul_lt_mul_of_pos_right hq_lt (by positivity)
        _ = R := by
            have hne : (4 * ((q : ℝ) + 1)) ≠ 0 := by positivity
            field_simp [hne]
    exact hle1.trans_lt (hlt2.trans_lt hlt3)
  have hg_ball : DifferentiableOn ℂ g (Metric.ball z₀ R) := hg.mono hball_U
  have hg_poly : DifferentiableOn ℂ g (openPolydisc z₀ (fun _ => 2 * r)) :=
    hg_ball.mono hpoly_sub
  have hA_poly : ∀ y ∈ openPolydisc z₀ (fun _ => 2 * r), ‖g y‖ ≤ A :=
    fun y hy => hA_bound y (hpoly_sub hy)
  let p : FormalMultilinearSeries ℂ (Cn q) ℂ := fun ℓ =>
    ∑ α ∈ (Standard.Calculus.midxEq (Fin q) ℓ).attach,
      (wirt α.1 0 g z₀ / (midxFact α.1 : ℂ)) •
        multiIdxCLM α.1 ℓ (Standard.Calculus.mem_midxEq.mp α.2)
  have hp_apply : ∀ (ℓ : ℕ) (v : Cn q),
      p ℓ (fun _ => v) = Poly.toFn (holoHomogPoly ℓ g z₀) v := by
    intro ℓ v
    rw [toFn_holoHomogPoly]
    dsimp only [p]
    simp only [sum_apply, smul_apply, smul_eq_mul, multiIdxCLM_apply_diag]
    exact Finset.sum_attach (Standard.Calculus.midxEq (Fin q) ℓ)
      (fun α => (wirt α 0 g z₀ / (midxFact α : ℂ)) * ∏ k : Fin q, v k ^ α k)
  let r₀ : ℝ≥0 := ⟨r / (2 ^ q : ℝ), by positivity⟩
  have hr₀_pos : 0 < r₀ := by
    change (0 : ℝ) < r / (2 ^ q : ℝ)
    positivity
  have hp_rad : (r₀ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound A fun ℓ => ?_
    have hnorm_le : ‖p ℓ‖ ≤ ∑ _α ∈ (Standard.Calculus.midxEq (Fin q) ℓ).attach,
        A / (2 * r) ^ ℓ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [norm_smul, norm_div, Complex.norm_natCast]
      have hfact_pos : (0 : ℝ) < (midxFact α.1 : ℝ) := Nat.cast_pos.mpr (midxFact_pos α.1)
      have hwirt := norm_wirt_le_of_openPolydisc (fun _ => h2r_pos) hg_poly hA_poly α.1
      have hprod_eq : (∏ k : Fin q, (2 * r) ^ (α.1 k)) = (2 * r) ^ ℓ := by
        rw [Finset.prod_pow_eq_pow_sum]
        exact congr_arg (fun m => (2 * r) ^ m) (Standard.Calculus.mem_midxEq.mp α.2)
      rw [hprod_eq] at hwirt
      have hmono := norm_multiIdxCLM_le α.1 ℓ (Standard.Calculus.mem_midxEq.mp α.2)
      calc (‖wirt α.1 0 g z₀‖ / (midxFact α.1 : ℝ)) *
            ‖multiIdxCLM α.1 ℓ (Standard.Calculus.mem_midxEq.mp α.2)‖
          ≤ (‖wirt α.1 0 g z₀‖ / (midxFact α.1 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = ‖wirt α.1 0 g z₀‖ / (midxFact α.1 : ℝ) := mul_one _
        _ ≤ (((midxFact α.1 : ℝ) * A / (2 * r) ^ ℓ) / (midxFact α.1 : ℝ)) :=
            div_le_div_of_nonneg_right hwirt hfact_pos.le
        _ = A / (2 * r) ^ ℓ := by field_simp [hfact_pos.ne']
    have hcard : (Standard.Calculus.midxEq (Fin q) ℓ).card ≤ 2 ^ (q * ℓ) := by
      have h1 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := fun m => by
        induction m with
        | zero => simp
        | succ k ih =>
          have h2 : (1 : ℕ) ≤ 2 ^ k := Nat.one_le_two_pow
          calc k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
            _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h2 _
            _ = 2 ^ (k + 1) := by ring
      calc (Standard.Calculus.midxEq (Fin q) ℓ).card
          ≤ (ℓ + 1) ^ q := card_midxEq_le
        _ ≤ (2 ^ ℓ) ^ q := Nat.pow_le_pow_left (h1 ℓ) q
        _ = 2 ^ (q * ℓ) := by rw [← pow_mul, mul_comm]
    calc ‖p ℓ‖ * (r₀ : ℝ) ^ ℓ
        ≤ ((Standard.Calculus.midxEq (Fin q) ℓ).card : ℝ) * (A / (2 * r) ^ ℓ) *
            (r / (2 ^ q : ℝ)) ^ ℓ := by
          refine mul_le_mul ?_ le_rfl (by positivity) (by positivity)
          refine hnorm_le.trans ?_
          simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul, le_refl]
      _ ≤ ((2 ^ (q * ℓ) : ℕ) : ℝ) * (A / (2 * r) ^ ℓ) * (r / (2 ^ q : ℝ)) ^ ℓ := by
          gcongr
      _ = A * (1 / 2 : ℝ) ^ ℓ := by
          rw [Nat.cast_pow, Nat.cast_ofNat, div_pow, mul_pow, ← pow_mul, one_div, inv_pow]
          have hr_ne : r ≠ 0 := hr_pos.ne'
          field_simp [hr_ne]
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (by positivity) (by norm_num)) hA_nn
      _ = A := mul_one A
  set ρ : ℝ≥0∞ := min (ENNReal.ofReal R) (r₀ : ℝ≥0∞)
  have hρ_pos : 0 < ρ := lt_min (ENNReal.ofReal_pos.mpr hR) (ENNReal.coe_pos.mpr hr₀_pos)
  refine ⟨p, ρ, ⟨hp_rad.trans' (min_le_right _ _), hρ_pos, ?_⟩⟩
  intro y hy
  have hy_ball : z₀ + y ∈ Metric.ball z₀ R := by
    rw [Metric.mem_ball, dist_self_add_left]
    have hy_lt : (‖y‖₊ : ℝ≥0∞) < ENNReal.ofReal R :=
      (mem_eball_zero_iff.mp hy).trans_le (min_le_left _ _)
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hR] at hy_lt
    exact hy_lt
  have hlift : DifferentiableOn ℂ (fun z => Cn.mk fun _ : Fin 1 => g z) (Metric.ball z₀ R) := by
    intro z hz
    have h0 : HasFDerivWithinAt g (fderivWithin ℂ g (Metric.ball z₀ R) z)
        (Metric.ball z₀ R) z :=
      (hg_ball z hz).hasFDerivWithinAt
    have he : (fun z => Cn.mk fun _ : Fin 1 => g z) =
        fun z => g z • (Cn.e (0 : Fin 1) : Cn 1) := by
      funext w
      apply Cn.ext
      intro j
      fin_cases j
      simp
    rw [he]
    exact (h0.smul_const (Cn.e (0 : Fin 1))).differentiableWithinAt
  have hsum_vec := hasSum_holoHomogMap_of_ball hlift hy_ball
  have hsum_scalar := (EuclideanSpace.proj (0 : Fin 1) : Cn 1 →L[ℂ] ℂ).hasSum hsum_vec
  refine hsum_scalar.congr_fun fun ℓ => ?_
  simp only [add_sub_cancel_left]
  rw [hp_apply ℓ y]
  rfl

/-- Every `ℂ`-differentiable scalar function on an open subset `U ⊆ Cn q` is `AnalyticOnNhd ℂ` on
`U`. -/
theorem differentiableOn_analyticOnNhd_cn {q : ℕ} {U : Set (Cn q)} (hUo : IsOpen U)
    {g : Cn q → ℂ} (hg : DifferentiableOn ℂ g U) :
    AnalyticOnNhd ℂ g U :=
  fun _ hz => differentiableOn_analyticAt_cn hUo hg hz

/-- Finite-sum closure of `AnalyticOnNhd`. -/
private theorem analyticOnNhd_sum {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {s : Finset ι} {f : ι → E → F} {U : Set E}
    (hf : ∀ i ∈ s, AnalyticOnNhd 𝕜 (f i) U) :
    AnalyticOnNhd 𝕜 (fun z => ∑ i ∈ s, f i z) U := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using analyticOnNhd_const
  | insert a s ha ih =>
    have hsum : (fun z => ∑ i ∈ insert a s, f i z) =
        fun z => f a z + ∑ i ∈ s, f i z := by
      funext z; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Every `ℂ`-differentiable `Cn n`-valued map on an open subset `U ⊆ Cn q` is `AnalyticOnNhd ℂ`
on `U`. -/
theorem differentiableOn_analyticOnNhd_cn_vec {q n : ℕ} {U : Set (Cn q)} (hUo : IsOpen U)
    {g : Cn q → Cn n} (hg : DifferentiableOn ℂ g U) :
    AnalyticOnNhd ℂ g U := by
  have hsum : g = fun z => ∑ i : Fin n, (fun w => g w i) z • (Cn.e i : Cn n) := by
    funext z
    apply Cn.ext
    intro j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hsum]
  refine analyticOnNhd_sum fun i _ => ?_
  have hcoord : DifferentiableOn ℂ (fun w => g w i) U := fun z hz =>
    (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).differentiableAt.comp_differentiableWithinAt z
      (hg z hz)
  exact (differentiableOn_analyticOnNhd_cn hUo hcoord).smul analyticOnNhd_const

/-- Every `ℂ`-differentiable map on an open subset `U` of a finite-dimensional complex normed space
`E` into a finite-dimensional complex normed space `F` is `AnalyticOnNhd ℂ` on `U`. -/
theorem differentiableOn_analyticOnNhd_finDim {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} (hUo : IsOpen U) {g : E → F} (hg : DifferentiableOn ℂ g U) :
    AnalyticOnNhd ℂ g U := by
  let bE := Module.finBasis ℂ E
  let bF := Module.finBasis ℂ F
  let eE : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    bE.equivFun.toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)).symm
  let eF : F ≃L[ℂ] Cn (Module.finrank ℂ F) :=
    bF.equivFun.toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)).symm
  let U' : Set (Cn (Module.finrank ℂ E)) := eE.symm ⁻¹' U
  have hU' : IsOpen U' := hUo.preimage eE.symm.continuous
  have hg' : DifferentiableOn ℂ (eF ∘ g ∘ eE.symm) U' :=
    eF.toContinuousLinearMap.differentiable.comp_differentiableOn
      (hg.comp eE.symm.differentiableOn fun _ hx => hx)
  have han' : AnalyticOnNhd ℂ (eF ∘ g ∘ eE.symm) U' :=
    differentiableOn_analyticOnNhd_cn_vec hU' hg'
  intro x hx
  have hx' : eE x ∈ U' := by simp [U', hx]
  have h1 : AnalyticAt ℂ (eF.symm ∘ (eF ∘ g ∘ eE.symm) ∘ eE) x :=
    (eF.symm.analyticAt _).comp ((han' (eE x) hx').comp (eE.analyticAt x))
  have heq : (eF.symm ∘ (eF ∘ g ∘ eE.symm) ∘ eE) = g := by
    funext z; simp
  rwa [heq] at h1

/-- Every `ℂ`-differentiable map on an open subset of a finite-dimensional complex normed space into
a finite-dimensional complex normed space is real-analytic (`AnalyticOnNhd ℝ`). -/
theorem differentiableOn_analyticOnNhd_real {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {U : Set E} (hUo : IsOpen U) {g : E → F} (hg : DifferentiableOn ℂ g U) :
    AnalyticOnNhd ℝ g U :=
  (differentiableOn_analyticOnNhd_finDim hUo hg).restrictScalars

/-- Complex conjugation preserves `AnalyticOnNhd ℝ`. -/
theorem analyticOnNhd_conj_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℂ} (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun x => conj (g x)) U :=
  fun x hx => (Complex.conjCLE.analyticAt _).comp (hg x hx)

/-- Real part preserves `AnalyticOnNhd ℝ`. -/
theorem analyticOnNhd_re_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℂ} (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun x => (g x).re) U :=
  fun x hx => (Complex.reCLM.analyticAt _).comp (hg x hx)

/-- Imaginary part preserves `AnalyticOnNhd ℝ`. -/
theorem analyticOnNhd_im_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℂ} (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun x => (g x).im) U :=
  fun x hx => (Complex.imCLM.analyticAt _).comp (hg x hx)

/-- Squared norm `‖g x‖ ^ 2` of a real-analytic complex function is real-analytic (`AnalyticOnNhd ℝ`). -/
theorem analyticOnNhd_norm_sq_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {g : E → ℂ} (hg : AnalyticOnNhd ℝ g U) :
    AnalyticOnNhd ℝ (fun x => ‖g x‖ ^ 2) U := by
  have heq : (fun x => ‖g x‖ ^ 2) = fun x => (g x).re * (g x).re + (g x).im * (g x).im := by
    funext x
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [heq]
  exact ((analyticOnNhd_re_real hg).mul (analyticOnNhd_re_real hg)).add
    ((analyticOnNhd_im_real hg).mul (analyticOnNhd_im_real hg))

private theorem differentiableOn_fderiv_prod_fst_dir {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {V : Set (ℂ × E)} (hVo : IsOpen V) {H : ℂ × E → G} (hH : DifferentiableOn ℂ H V) :
    DifferentiableOn ℂ (fun p : ℂ × E => fderiv ℂ H p ((1 : ℂ), (0 : E))) V := by
  let bE := Module.finBasis ℂ E
  let eE : E ≃L[ℂ] Cn (Module.finrank ℂ E) :=
    bE.equivFun.toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)).symm
  let eC : ℂ ≃L[ℂ] Cn 1 :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ => ℂ)).symm
  let eP : (ℂ × E) ≃L[ℂ] Cn (1 + Module.finrank ℂ E) :=
    (eC.prodCongr eE).trans paramEquiv
  let V' : Set (Cn (1 + Module.finrank ℂ E)) := eP.symm ⁻¹' V
  have hV' : IsOpen V' := hVo.preimage eP.symm.continuous
  have hH' : DifferentiableOn ℂ (H ∘ eP.symm) V' :=
    hH.comp eP.symm.differentiableOn fun _ hx => hx
  have hfd' : DifferentiableOn ℂ
      (fun y => fderiv ℂ (H ∘ eP.symm) y (eP ((1 : ℂ), (0 : E)))) V' := by
    have hfd := differentiableOn_fderiv_complex hV' hH'
    exact (ContinuousLinearMap.apply ℂ G (eP ((1 : ℂ), (0 : E)))).differentiable.comp_differentiableOn
      hfd
  have hcomp : DifferentiableOn ℂ
      ((fun y => fderiv ℂ (H ∘ eP.symm) y (eP ((1 : ℂ), (0 : E)))) ∘ eP) V :=
    hfd'.comp eP.differentiableOn fun p hp => by simp [V', hp]
  refine hcomp.congr fun p hp => ?_
  dsimp only [Function.comp_apply]
  have h1 : (H ∘ eP.symm) ∘ eP = H := funext fun q => by simp
  have hpV' : eP p ∈ V' := by simp [V', hp]
  have hAt : DifferentiableAt ℂ (H ∘ eP.symm) (eP p) :=
    hH'.differentiableAt (hV'.mem_nhds hpV')
  have hchain : fderiv ℂ ((H ∘ eP.symm) ∘ eP) p =
      (fderiv ℂ (H ∘ eP.symm) (eP p)).comp (eP : (ℂ × E) →L[ℂ] Cn (1 + Module.finrank ℂ E)) :=
    (hAt.hasFDerivAt.comp p eP.hasFDerivAt).fderiv
  rw [h1] at hchain
  exact congrArg (fun L => L ((1 : ℂ), (0 : E))) hchain

/-- Parametric holomorphy of iterated `ζ`-derivatives: if `F : ℂ × E → G` is jointly
`ℂ`-differentiable on `D ×ˢ U` (`D ⊆ ℂ` open, `U ⊆ E` open), then `(ζ, a) ↦ iteratedDeriv m (F (·, a)) ζ`
is jointly `ℂ`-differentiable on `D ×ˢ U`. -/
theorem differentiableOn_iteratedDeriv_prod {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {D : Set ℂ} (hDo : IsOpen D) {U : Set E} (hUo : IsOpen U)
    {F : ℂ × E → G} (hF : DifferentiableOn ℂ F (D ×ˢ U)) :
    ∀ m : ℕ, DifferentiableOn ℂ
      (fun p : ℂ × E => iteratedDeriv m (fun ζ : ℂ => F (ζ, p.2)) p.1) (D ×ˢ U)
  | 0 => by simpa [iteratedDeriv_zero] using hF
  | m + 1 => by
    have ih := differentiableOn_iteratedDeriv_prod hDo hUo hF m
    have hV : IsOpen (D ×ˢ U) := hDo.prod hUo
    have hfd := differentiableOn_fderiv_prod_fst_dir hV ih
    refine hfd.congr fun p hp => ?_
    rw [iteratedDeriv_succ]
    let H : ℂ × E → G := fun q => iteratedDeriv m (fun ζ : ℂ => F (ζ, q.2)) q.1
    have hHAt : DifferentiableAt ℂ H p := ih.differentiableAt (hV.mem_nhds hp)
    have hslice : HasDerivAt (fun ζ : ℂ => H (ζ, p.2))
        (fderiv ℂ H p ((1 : ℂ), (0 : E))) p.1 := by
      have hlin : HasDerivAt (fun ζ : ℂ => (ζ, p.2)) ((1 : ℂ), (0 : E)) p.1 :=
        (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
      exact hHAt.hasFDerivAt.comp_hasDerivAt p.1 hlin
    exact hslice.deriv

/-- Parameter-slice holomorphy of `ζ`-derivatives at `ζ₀ ∈ D`. -/
theorem differentiableOn_iteratedDeriv_param {E G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    {D : Set ℂ} (hDo : IsOpen D) {U : Set E} (hUo : IsOpen U)
    {F : ℂ × E → G} (hF : DifferentiableOn ℂ F (D ×ˢ U))
    {ζ₀ : ℂ} (hζ₀ : ζ₀ ∈ D) (m : ℕ) :
    DifferentiableOn ℂ (fun a : E => iteratedDeriv m (fun ζ : ℂ => F (ζ, a)) ζ₀) U :=
  (differentiableOn_iteratedDeriv_prod hDo hUo hF m).comp
    ((differentiable_const ζ₀).prodMk differentiable_id).differentiableOn
    fun _ ha => ⟨hζ₀, ha⟩

end HolomorphicIdentityAndAnalyticity

/-! ### 3. Connectedness of complements of locally holomorphic zero sets -/

section HolomorphicZeroSetComplement

/-- Local ball connectedness for Part (b) of `found:analytic-zero-sets`: if `Metric.ball z₀ r ⊆ U`
with `U` open and connected, `g : E → ℂ` is holomorphic on `U` and not identically zero on `U`, and
`Z ∩ Metric.ball z₀ r ⊆ {w | g w = 0}` with `Metric.ball z₀ r \ Z` open, then
`Metric.ball z₀ r \ Z` is path-connected and hence connected (`IsConnected`). -/
theorem locally_holomorphic_zero_set_ball_connected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z₀ : E} {r : ℝ} (hr : 0 < r)
    {U : Set E} (hUo : IsOpen U) (hUc : IsPreconnected U) (hBU : Metric.ball z₀ r ⊆ U)
    {g : E → ℂ} (hg : DifferentiableOn ℂ g U) (hgne : ∃ w ∈ U, g w ≠ 0)
    {Z : Set E} (hBZ_open : IsOpen (Metric.ball z₀ r \ Z))
    (hZg : Z ∩ Metric.ball z₀ r ⊆ {w | g w = 0}) :
    IsConnected (Metric.ball z₀ r \ Z) := by
  have hne_BZ : (Metric.ball z₀ r \ Z).Nonempty := by
    obtain ⟨p₀, hp₀B, hp₀ne⟩ := differentiableOn_exists_ne_zero_of_open_subset
      hUo hUc hg hgne Metric.isOpen_ball ⟨z₀, Metric.mem_ball_self hr⟩ hBU
    refine ⟨p₀, hp₀B, fun hp₀Z => hp₀ne (hZg ⟨hp₀Z, hp₀B⟩)⟩
  refine IsPathConnected.isConnected ?_
  rw [isPathConnected_iff]
  refine ⟨hne_BZ, ?_⟩
  intro x hx y hy
  have perturb : ∀ p ∈ Metric.ball z₀ r \ Z,
      ∃ p' ∈ Metric.ball z₀ r \ Z, g p' ≠ 0 ∧ JoinedIn (Metric.ball z₀ r \ Z) p p' := by
    intro p hp
    obtain ⟨rp, hrp, hballp⟩ := Metric.isOpen_iff.mp hBZ_open p hp
    have hballp_U : Metric.ball p rp ⊆ U := hballp.trans (Set.sdiff_subset.trans hBU)
    obtain ⟨p', hp'B, hp'ne⟩ := differentiableOn_exists_ne_zero_of_open_subset
      hUo hUc hg hgne Metric.isOpen_ball ⟨p, Metric.mem_ball_self hrp⟩ hballp_U
    have hp'_BZ : p' ∈ Metric.ball z₀ r \ Z := hballp hp'B
    have hjoined_ball : JoinedIn (Metric.ball p rp) p p' :=
      ((convex_ball p rp).isPathConnected ⟨p, Metric.mem_ball_self hrp⟩).joinedIn
        p (Metric.mem_ball_self hrp) p' hp'B
    exact ⟨p', hp'_BZ, hp'ne, hjoined_ball.mono hballp⟩
  obtain ⟨x', hx'BZ, hx'ne, hxx'⟩ := perturb x hx
  obtain ⟨y', hy'BZ, hy'ne, hyy'⟩ := perturb y hy
  have hx'y' : JoinedIn (Metric.ball z₀ r \ Z) x' y' := by
    let L : ℂ → E := fun ζ => x' + ζ • (y' - x')
    let Ω : Set ℂ := L ⁻¹' Metric.ball z₀ r
    have hL_diff : Differentiable ℂ L :=
      (differentiable_const x').add (differentiable_id.smul_const (y' - x'))
    have hΩ_open : IsOpen Ω := Metric.isOpen_ball.preimage hL_diff.continuous
    have hΩ_conv : Convex ℝ Ω := by
      intro ζ₁ hζ₁ ζ₂ hζ₂ a b ha hb hab
      change L (a • ζ₁ + b • ζ₂) ∈ Metric.ball z₀ r
      have haff : L (a • ζ₁ + b • ζ₂) = a • L ζ₁ + b • L ζ₂ := by
        simp only [L]
        calc x' + (a • ζ₁ + b • ζ₂) • (y' - x')
            = (a + b) • x' + (a • ζ₁ + b • ζ₂) • (y' - x') := by rw [hab, one_smul]
          _ = (a • x' + b • x') + (a • (ζ₁ • (y' - x')) + b • (ζ₂ • (y' - x'))) := by
              rw [add_smul, add_smul, smul_assoc, smul_assoc]
          _ = a • (x' + ζ₁ • (y' - x')) + b • (x' + ζ₂ • (y' - x')) := by
              simp only [smul_add]; abel
      rw [haff]
      exact (convex_ball z₀ r) hζ₁ hζ₂ ha hb hab
    have hΩ_pre : IsPreconnected Ω := hΩ_conv.isPreconnected
    have h0Ω : (0 : ℂ) ∈ Ω := by simpa [Ω, L] using hx'BZ.1
    have h1Ω : (1 : ℂ) ∈ Ω := by simpa [Ω, L] using hy'BZ.1
    let h : ℂ → ℂ := g ∘ L
    have hh_diff : DifferentiableOn ℂ h Ω :=
      hg.comp hL_diff.differentiableOn fun _ hζ => hBU hζ
    have hh_an : AnalyticOnNhd ℂ h Ω := hh_diff.analyticOnNhd hΩ_open
    have hh0 : h 0 ≠ 0 := by simpa [h, L] using hx'ne
    have hh1 : h 1 ≠ 0 := by simpa [h, L] using hy'ne
    set M : ℝ := max ‖x' - z₀‖ ‖y' - z₀‖
    have hM_lt : M < r := max_lt
      (by simpa [Metric.mem_ball, dist_eq_norm] using hx'BZ.1)
      (by simpa [Metric.mem_ball, dist_eq_norm] using hy'BZ.1)
    set δ : ℝ := (r - M) / (2 * (‖y' - x'‖ + 1))
    have hδ_pos : 0 < δ := by positivity
    have hstrip_sub : ∀ (t s : ℝ), t ∈ Set.Icc (0 : ℝ) 1 → s ∈ Set.Icc (-δ) δ →
        ((t : ℂ) + (s : ℂ) * Complex.I) ∈ Ω := by
      intro t s ht hs
      change L ((t : ℂ) + (s : ℂ) * Complex.I) ∈ Metric.ball z₀ r
      rw [Metric.mem_ball, dist_eq_norm]
      have hdecomp : L ((t : ℂ) + (s : ℂ) * Complex.I) - z₀ =
          ((1 - t) • (x' - z₀) + t • (y' - z₀)) + ((s : ℂ) * Complex.I) • (y' - x') := by
        simp only [L]
        rw [add_smul, Complex.coe_smul]
        module
      have hnorm1 : ‖(1 - t) • (x' - z₀) + t • (y' - z₀)‖ ≤ M := by
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        calc ‖(1 - t) • (x' - z₀) + t • (y' - z₀)‖
            ≤ ‖(1 - t) • (x' - z₀)‖ + ‖t • (y' - z₀)‖ := norm_add_le _ _
          _ = (1 - t) * ‖x' - z₀‖ + t * ‖y' - z₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht.1]
          _ ≤ (1 - t) * M + t * M :=
              add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) h1t)
                (mul_le_mul_of_nonneg_left (le_max_right _ _) ht.1)
          _ = M := by ring
      have hnorm2 : ‖((s : ℂ) * Complex.I) • (y' - x')‖ ≤ (r - M) / 2 := by
        rw [norm_smul, Complex.norm_mul, Complex.norm_real, Complex.norm_I, mul_one]
        have hs_le : ‖s‖ ≤ δ := abs_le.mpr hs
        calc ‖s‖ * ‖y' - x'‖ ≤ δ * ‖y' - x'‖ := mul_le_mul_of_nonneg_right hs_le (norm_nonneg _)
          _ ≤ δ * (‖y' - x'‖ + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hδ_pos.le
          _ = (r - M) / 2 := by
              dsimp only [δ]
              have hne : (‖y' - x'‖ + 1) ≠ 0 := by positivity
              field_simp [hne]
      calc ‖L ((t : ℂ) + (s : ℂ) * Complex.I) - z₀‖
          ≤ ‖(1 - t) • (x' - z₀) + t • (y' - z₀)‖ + ‖((s : ℂ) * Complex.I) • (y' - x')‖ := by
            rw [hdecomp]; exact norm_add_le _ _
        _ ≤ M + (r - M) / 2 := add_le_add hnorm1 hnorm2
        _ < r := by linarith
    have hh_cont0 : ContinuousAt h 0 := (hh_an 0 h0Ω).continuousAt
    have hh_cont1 : ContinuousAt h 1 := (hh_an 1 h1Ω).continuousAt
    obtain ⟨r0, hr0_pos, hr0_ne⟩ := Metric.mem_nhds_iff.mp (hh_cont0.eventually_ne hh0)
    obtain ⟨r1, hr1_pos, hr1_ne⟩ := Metric.mem_nhds_iff.mp (hh_cont1.eventually_ne hh1)
    set δ₁ : ℝ := min δ (min (r0 / 2) (r1 / 2))
    have hδ₁_pos : 0 < δ₁ := lt_min hδ_pos (lt_min (half_pos hr0_pos) (half_pos hr1_pos))
    have hδ₁_le : δ₁ ≤ δ := min_le_left _ _
    have hvis0 : ∀ s ∈ Set.Icc (0 : ℝ) δ₁, h ((s : ℂ) * Complex.I) ≠ 0 := by
      intro s hs
      apply hr0_ne
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_mul, Complex.norm_real, Complex.norm_I,
        mul_one, Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (half_lt_self hr0_pos))
    have hvis1 : ∀ s ∈ Set.Icc (0 : ℝ) δ₁, h (1 + (s : ℂ) * Complex.I) ≠ 0 := by
      intro s hs
      apply hr1_ne
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg hs.1]
      exact hs.2.trans_lt (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
        (half_lt_self hr1_pos))
    let K : Set ℂ :=
      Complex.equivRealProdCLM.symm '' (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) δ₁)
    have hK_compact : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).image Complex.equivRealProdCLM.symm.continuous
    have hK_sub_Ω : K ⊆ Ω := by
      rintro ζ ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
      have heq : Complex.equivRealProdCLM.symm (t, s) = (t : ℂ) + (s : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [heq]
      exact hstrip_sub t s ht ⟨by linarith [hs.1], hs.2.trans hδ₁_le⟩
    let S : Set ℂ := {ζ ∈ K | h ζ = 0}
    have hS_compact : IsCompact S := by
      have hcont_K : ContinuousOn h K := (hh_diff.continuousOn).mono hK_sub_Ω
      have hcl_sub : IsClosed ((Subtype.val : K → ℂ) ⁻¹' S) := by
        have hcont_sub : Continuous (fun ζ : K => h ζ.1) :=
          continuousOn_iff_continuous_domRestrict.mp hcont_K
        have heq_sub : ((Subtype.val : K → ℂ) ⁻¹' S) = (fun ζ : K => h ζ.1) ⁻¹' {0} := by
          ext ⟨ζ, hζ⟩; simp [S]
        rw [heq_sub]
        exact isClosed_singleton.preimage hcont_sub
      have hcomp_sub : IsCompact ((Subtype.val : K → ℂ) ⁻¹' S) := by
        have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
        exact hcl_sub.isCompact
      have himg : Subtype.val '' ((Subtype.val : K → ℂ) ⁻¹' S) = S := by
        ext ζ
        simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
          exists_eq_right, S, Set.mem_ofPred_eq]
        tauto
      rw [← himg]
      exact hcomp_sub.image continuous_subtype_val
    have hS_isolated : ∀ ζ ∈ S, ∃ V ∈ 𝓝 ζ, ∀ w ∈ V, w ∈ S → w = ζ := by
      intro ζ hζS
      have hζΩ : ζ ∈ Ω := hK_sub_Ω hζS.1
      rcases (hh_an ζ hζΩ).eventually_eq_zero_or_eventually_ne_zero with hev0 | hne0
      · exfalso
        have hzeroΩ := hh_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_pre hζΩ hev0
        exact hh0 (hzeroΩ h0Ω)
      · rw [eventually_nhdsWithin_iff] at hne0
        refine ⟨{w | w ≠ ζ → h w ≠ 0}, hne0, fun w hw hwS => ?_⟩
        by_contra hne_w
        exact hw hne_w hwS.2
    have hS_finite : S.Finite := by
      let U : ∀ ζ ∈ S, Set ℂ := fun ζ hζ => Classical.choose (hS_isolated ζ hζ)
      have hU_nhds : ∀ ζ (hζ : ζ ∈ S), U ζ hζ ∈ 𝓝 ζ :=
        fun ζ hζ => (Classical.choose_spec (hS_isolated ζ hζ)).1
      obtain ⟨t, hSt⟩ := hS_compact.elim_nhds_subcover' U hU_nhds
      refine (t.finite_toSet.image Subtype.val).subset ?_
      intro w hwS
      obtain ⟨⟨ζ, hζS⟩, hζt, hwU⟩ := Set.mem_iUnion₂.mp (hSt hwS)
      have hw_eq : w = ζ := (Classical.choose_spec (hS_isolated ζ hζS)).2 w hwU hwS
      exact ⟨⟨ζ, hζS⟩, hζt, hw_eq.symm⟩
    have him_diff : (Set.Ioo (0 : ℝ) δ₁ \ Complex.im '' S).Nonempty :=
      ((Set.Ioo_infinite hδ₁_pos).sdiff (hS_finite.image Complex.im)).nonempty
    obtain ⟨t₀, ht₀_Ioo, ht₀_not⟩ := him_diff
    have ht₀_Icc : t₀ ∈ Set.Icc (0 : ℝ) δ₁ := ⟨ht₀_Ioo.1.le, ht₀_Ioo.2.le⟩
    have mem_BZ_of_h_ne : ∀ ζ ∈ Ω, h ζ ≠ 0 → L ζ ∈ Metric.ball z₀ r \ Z := by
      intro ζ hζΩ hhne
      refine ⟨hζΩ, fun hZ => hhne (hZg ⟨hZ, hζΩ⟩)⟩
    have hseg1 : JoinedIn (Metric.ball z₀ r \ Z) x' (L ((t₀ : ℂ) * Complex.I)) := by
      refine JoinedIn.ofLine (f := fun s : ℝ => L (((s * t₀ : ℝ) : ℂ) * Complex.I))
        ?_ (by simp [L]) (by simp [L]) ?_
      · exact (hL_diff.continuous.comp
          ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
            continuous_const)).continuousOn
      · rintro _ ⟨s, hs, rfl⟩
        have hst₀ : s * t₀ ∈ Set.Icc (0 : ℝ) δ₁ :=
          ⟨mul_nonneg hs.1 ht₀_Ioo.1.le,
           (mul_le_of_le_one_left ht₀_Ioo.1.le hs.2).trans ht₀_Ioo.2.le⟩
        have hζΩ : (((s * t₀ : ℝ) : ℂ) * Complex.I) ∈ Ω := by
          simpa using hstrip_sub 0 (s * t₀) ⟨le_rfl, zero_le_one⟩
            ⟨by linarith [hst₀.1], hst₀.2.trans hδ₁_le⟩
        exact mem_BZ_of_h_ne _ hζΩ (hvis0 (s * t₀) hst₀)
    have hseg2 : JoinedIn (Metric.ball z₀ r \ Z)
        (L ((t₀ : ℂ) * Complex.I)) (L (1 + (t₀ : ℂ) * Complex.I)) := by
      refine JoinedIn.ofLine (f := fun s : ℝ => L ((s : ℂ) + (t₀ : ℂ) * Complex.I))
        ?_ (by simp [L]) (by simp [L]) ?_
      · exact (hL_diff.continuous.comp
          (Complex.continuous_ofReal.add continuous_const)).continuousOn
      · rintro _ ⟨s, hs, rfl⟩
        have hζK : ((s : ℂ) + (t₀ : ℂ) * Complex.I) ∈ K := by
          refine ⟨(s, t₀), ⟨hs, ht₀_Icc⟩, ?_⟩
          apply Complex.ext <;> simp
        have hζΩ : ((s : ℂ) + (t₀ : ℂ) * Complex.I) ∈ Ω := hK_sub_Ω hζK
        have hhne : h ((s : ℂ) + (t₀ : ℂ) * Complex.I) ≠ 0 := by
          intro hh0_s
          apply ht₀_not
          refine ⟨(s : ℂ) + (t₀ : ℂ) * Complex.I, ⟨hζK, hh0_s⟩, by simp⟩
        exact mem_BZ_of_h_ne _ hζΩ hhne
    have hseg3 : JoinedIn (Metric.ball z₀ r \ Z) (L (1 + (t₀ : ℂ) * Complex.I)) y' := by
      refine JoinedIn.ofLine (f := fun s : ℝ => L (1 + (((1 - s) * t₀ : ℝ) : ℂ) * Complex.I))
        ?_ (by simp [L]) (by simp [L]) ?_
      · exact (hL_diff.continuous.comp (continuous_const.add
          ((Complex.continuous_ofReal.comp
            ((continuous_const.sub continuous_id).mul continuous_const)).mul
            continuous_const))).continuousOn
      · rintro _ ⟨s, hs, rfl⟩
        have h1s : (1 - s) * t₀ ∈ Set.Icc (0 : ℝ) δ₁ :=
          ⟨mul_nonneg (sub_nonneg.mpr hs.2) ht₀_Ioo.1.le,
           (mul_le_of_le_one_left ht₀_Ioo.1.le (sub_le_self 1 hs.1)).trans ht₀_Ioo.2.le⟩
        have hζΩ : (1 + (((1 - s) * t₀ : ℝ) : ℂ) * Complex.I) ∈ Ω := by
          simpa using hstrip_sub 1 ((1 - s) * t₀) ⟨zero_le_one, le_rfl⟩
            ⟨by linarith [h1s.1], h1s.2.trans hδ₁_le⟩
        exact mem_BZ_of_h_ne _ hζΩ (hvis1 ((1 - s) * t₀) h1s)
    exact (hseg1.trans hseg2).trans hseg3
  exact (hxx'.trans hx'y').trans hyy'.symm

/-- Part (b) of `found:analytic-zero-sets` in an arbitrary complex normed space:
if `D` is open and connected, `Z ⊆ D` is relatively closed in `D` and locally contained in the
zero set of a non-identically-zero holomorphic function on a connected open neighborhood, then
`D \ Z` is open, dense in `D` (`D ⊆ closure (D \ Z)`), and connected (`IsConnected`). -/
theorem locally_holomorphic_zero_set_compl_open_dense_connected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D Z : Set E} (hDo : IsOpen D) (hDc : IsConnected D)
    (_hZD : Z ⊆ D) (hZcl : IsClosed ({x : D | x.1 ∈ Z} : Set D))
    (hloc : ∀ z ∈ Z, ∃ U : Set E, IsOpen U ∧ IsConnected U ∧ z ∈ U ∧ U ⊆ D ∧
      ∃ g : E → ℂ, DifferentiableOn ℂ g U ∧ (∃ w ∈ U, g w ≠ 0) ∧ Z ∩ U ⊆ {w ∈ U | g w = 0}) :
    IsOpen (D \ Z) ∧ D ⊆ closure (D \ Z) ∧ IsConnected (D \ Z) := by
  have hDZ_open : IsOpen (D \ Z) := by
    have himg : Subtype.val '' (({x : D | x.1 ∈ Z} : Set D)ᶜ) = D \ Z := by
      ext x
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_ofPred_eq, Subtype.exists,
        exists_and_right, exists_eq_right, Set.mem_sdiff]
      tauto
    rw [← himg]
    exact hDo.isOpenMap_subtype_val _ hZcl.isOpen_compl
  have hDZ_dense_and_local :
      (∀ z ∈ D, ∀ W : Set E, IsOpen W → z ∈ W → (W ∩ (D \ Z)).Nonempty) ∧
      (∀ z ∈ D, ∃ B : Set E, IsOpen B ∧ z ∈ B ∧ B ⊆ D ∧ IsConnected (B \ Z)) := by
    constructor
    · intro z hzD W hWo hzW
      by_cases hzZ : z ∈ Z
      · obtain ⟨U, hUo, hUc, hzU, hUD, g, hg, hgne, hZg⟩ := hloc z hzZ
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (hWo.inter hUo) z ⟨hzW, hzU⟩
        have hball_U : Metric.ball z r ⊆ U := hball.trans Set.inter_subset_right
        obtain ⟨p, hpB, hpne⟩ := differentiableOn_exists_ne_zero_of_open_subset
          hUo hUc.isPreconnected hg hgne Metric.isOpen_ball ⟨z, Metric.mem_ball_self hr⟩ hball_U
        refine ⟨p, (hball hpB).1, hUD (hball_U hpB), fun hpZ => hpne (hZg ⟨hpZ, hball_U hpB⟩).2⟩
      · exact ⟨z, hzW, hzD, hzZ⟩
    · intro z hzD
      by_cases hzZ : z ∈ Z
      · obtain ⟨U, hUo, hUc, hzU, hUD, g, hg, hgne, hZg⟩ := hloc z hzZ
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo z hzU
        have hBZ_open : IsOpen (Metric.ball z r \ Z) := by
          have heq : Metric.ball z r \ Z = Metric.ball z r ∩ (D \ Z) := by
            ext w; constructor
            · rintro ⟨hwB, hwZ⟩; exact ⟨hwB, hUD (hball hwB), hwZ⟩
            · rintro ⟨hwB, _, hwZ⟩; exact ⟨hwB, hwZ⟩
          rw [heq]
          exact Metric.isOpen_ball.inter hDZ_open
        have hZg_ball : Z ∩ Metric.ball z r ⊆ {w | g w = 0} :=
          fun w ⟨hwZ, hwB⟩ => (hZg ⟨hwZ, hball hwB⟩).2
        have hconn := locally_holomorphic_zero_set_ball_connected hr hUo hUc.isPreconnected hball
          hg hgne hBZ_open hZg_ball
        exact ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, hball.trans hUD, hconn⟩
      · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hDZ_open z ⟨hzD, hzZ⟩
        have hB_eq : Metric.ball z r \ Z = Metric.ball z r := by
          ext w; constructor
          · exact fun hw => hw.1
          · exact fun hw => ⟨hw, (hball hw).2⟩
        refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr,
          hball.trans Set.sdiff_subset, ?_⟩
        rw [hB_eq]
        exact Metric.isConnected_ball hr
  have hDZ_dense : D ⊆ closure (D \ Z) := by
    intro z hzD
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨w, hwB, hwDZ⟩ := hDZ_dense_and_local.1 z hzD (Metric.ball z ε)
      Metric.isOpen_ball (Metric.mem_ball_self hε)
    exact ⟨w, hwDZ, by simpa [Metric.mem_ball, dist_comm] using hwB⟩
  have hDZ_nonempty : (D \ Z).Nonempty := by
    obtain ⟨z₀, hz₀D⟩ := hDc.nonempty
    obtain ⟨B, _, _, hBD, hBconn⟩ := hDZ_dense_and_local.2 z₀ hz₀D
    obtain ⟨w, hwB, hwZ⟩ := hBconn.nonempty
    exact ⟨w, hBD hwB, hwZ⟩
  have hDZ_preconnected : IsPreconnected (D \ Z) := by
    rw [isPreconnected_iff_subset_of_disjoint]
    intro u v huo hvo hsub hdisj
    let Utilde : Set E := ⋃₀ {W : Set E | IsOpen W ∧ W ⊆ D ∧ W \ Z ⊆ u}
    let Vtilde : Set E := ⋃₀ {W : Set E | IsOpen W ∧ W ⊆ D ∧ W \ Z ⊆ v}
    have hUo : IsOpen Utilde := isOpen_sUnion fun _ hW => hW.1
    have hVo : IsOpen Vtilde := isOpen_sUnion fun _ hW => hW.1
    have hD_cov : D ⊆ Utilde ∪ Vtilde := by
      intro z hzD
      obtain ⟨B, hBo, hzB, hBD, hBconn⟩ := hDZ_dense_and_local.2 z hzD
      have hBsub : B \ Z ⊆ u ∪ v := fun w hw => hsub ⟨hBD hw.1, hw.2⟩
      have hBdisj : (B \ Z) ∩ (u ∩ v) = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        intro w ⟨hwBZ, hwu, hwv⟩
        have : w ∈ (D \ Z) ∩ (u ∩ v) := ⟨⟨hBD hwBZ.1, hwBZ.2⟩, hwu, hwv⟩
        rw [hdisj] at this
        exact this
      rcases (isPreconnected_iff_subset_of_disjoint.mp hBconn.isPreconnected)
          u v huo hvo hBsub hBdisj with hBu | hBv
      · exact Or.inl (Set.mem_sUnion.mpr ⟨B, ⟨hBo, hBD, hBu⟩, hzB⟩)
      · exact Or.inr (Set.mem_sUnion.mpr ⟨B, ⟨hBo, hBD, hBv⟩, hzB⟩)
    have hD_disj : D ∩ (Utilde ∩ Vtilde) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro z ⟨hzD, ⟨W₁, hW₁, hzW₁⟩, ⟨W₂, hW₂, hzW₂⟩⟩
      obtain ⟨w, ⟨hwW₁, hwW₂⟩, hwDZ⟩ :=
        hDZ_dense_and_local.1 z hzD (W₁ ∩ W₂) (hW₁.1.inter hW₂.1) ⟨hzW₁, hzW₂⟩
      have hwu : w ∈ u := hW₁.2.2 ⟨hwW₁, hwDZ.2⟩
      have hwv : w ∈ v := hW₂.2.2 ⟨hwW₂, hwDZ.2⟩
      have : w ∈ (D \ Z) ∩ (u ∩ v) := ⟨hwDZ, hwu, hwv⟩
      rw [hdisj] at this
      exact this
    rcases (isPreconnected_iff_subset_of_disjoint.mp hDc.isPreconnected)
        Utilde Vtilde hUo hVo hD_cov hD_disj with hDU | hDV
    · left
      intro w ⟨hwD, hwZ⟩
      obtain ⟨W, hW, hwW⟩ := Set.mem_sUnion.mp (hDU hwD)
      exact hW.2.2 ⟨hwW, hwZ⟩
    · right
      intro w ⟨hwD, hwZ⟩
      obtain ⟨W, hW, hwW⟩ := Set.mem_sUnion.mp (hDV hwD)
      exact hW.2.2 ⟨hwW, hwZ⟩
  exact ⟨hDZ_open, hDZ_dense, ⟨hDZ_nonempty, hDZ_preconnected⟩⟩

/-- Global holomorphic specialization of `locally_holomorphic_zero_set_compl_open_dense_connected`:
for a single non-identically-zero holomorphic function `g : E → ℂ` on open connected `D`,
`{z ∈ D | g z ≠ 0}` is open, dense in `D`, and connected. -/
theorem holomorphic_zero_set_compl_open_dense_connected {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {D : Set E} (hDo : IsOpen D) (hDc : IsConnected D)
    {g : E → ℂ} (hg : DifferentiableOn ℂ g D) (hgne : ∃ w ∈ D, g w ≠ 0) :
    let A : Set E := {z ∈ D | g z ≠ 0}
    IsOpen A ∧ D ⊆ closure A ∧ IsConnected A := by
  let Z : Set E := {z ∈ D | g z = 0}
  have hA_eq : {z ∈ D | g z ≠ 0} = D \ Z := by
    ext z; simp [Z]
  have hZcl : IsClosed ({x : D | x.1 ∈ Z} : Set D) := by
    have hcont : Continuous (fun x : D => g x.1) :=
      continuousOn_iff_continuous_domRestrict.mp hg.continuousOn
    have heq : ({x : D | x.1 ∈ Z} : Set D) = (fun x : D => g x.1) ⁻¹' {0} := by
      ext ⟨x, _⟩; simp [Z]
    rw [heq]
    exact isClosed_singleton.preimage hcont
  have hres := locally_holomorphic_zero_set_compl_open_dense_connected hDo hDc
    (fun _ hz => hz.1) hZcl fun z hzZ =>
      ⟨D, hDo, hDc, hzZ.1, Set.Subset.rfl, g, hg, hgne,
        fun w ⟨hwZ, _⟩ => ⟨hwZ.1, hwZ.2⟩⟩
  simpa [hA_eq] using hres

/-- Evaluation of any complex multivariate polynomial `P : MvPolynomial (Fin N) ℂ` on `Cn N` is
entire (`Differentiable ℂ`). -/
theorem differentiable_mvPolynomial_cn {N : ℕ} (P : MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ (fun a : Cn N => MvPolynomial.eval (fun k => a k) P) := by
  let e : Cn N →L[ℂ] (Fin N → ℂ) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin N => ℂ)).toContinuousLinearMap
  have h1 : DifferentiableOn ℂ (fun x : Fin N → ℂ => MvPolynomial.eval x P) Set.univ :=
    (AnalyticOnNhd.eval_mvPolynomial P).differentiableOn
  exact (differentiableOn_univ.mp h1).comp e.differentiable

/-- A nonzero complex multivariate polynomial `P : MvPolynomial (Fin N) ℂ` does not vanish
identically on `Cn N`. -/
theorem mvPolynomial_exists_eval_ne_zero_cn {N : ℕ} {P : MvPolynomial (Fin N) ℂ} (hP : P ≠ 0) :
    ∃ a : Cn N, MvPolynomial.eval (fun k => a k) P ≠ 0 := by
  by_contra h
  push Not at h
  apply hP
  apply MvPolynomial.funext
  intro x
  simpa using h (WithLp.toLp 2 x)

/-- Nonvanishing locus `{a ∈ D | P(a) ≠ 0}` of a nonzero complex polynomial `P` on an open
connected set `D ⊆ Cn N` is open, dense in `D`, and connected. -/
theorem mvPolynomial_zero_set_compl_open_dense_connected {N : ℕ} {D : Set (Cn N)}
    (hDo : IsOpen D) (hDc : IsConnected D) {P : MvPolynomial (Fin N) ℂ} (hP : P ≠ 0) :
    let A : Set (Cn N) := {a ∈ D | MvPolynomial.eval (fun k => a k) P ≠ 0}
    IsOpen A ∧ D ⊆ closure A ∧ IsConnected A := by
  have hg : DifferentiableOn ℂ (fun a : Cn N => MvPolynomial.eval (fun k => a k) P) Set.univ :=
    (differentiable_mvPolynomial_cn P).differentiableOn
  obtain ⟨w₀, hw₀⟩ := mvPolynomial_exists_eval_ne_zero_cn hP
  obtain ⟨w, hwD, hwne⟩ := differentiableOn_exists_ne_zero_of_open_subset
    isOpen_univ isPreconnected_univ hg ⟨w₀, Set.mem_univ w₀, hw₀⟩
    hDo hDc.nonempty (Set.subset_univ D)
  exact holomorphic_zero_set_compl_open_dense_connected hDo hDc
    (hg.mono (Set.subset_univ D)) ⟨w, hwD, hwne⟩

/-- Global specialization on `ℂ^N`: for any nonzero `P : MvPolynomial (Fin N) ℂ`,
`A := {a : Cn N | MvPolynomial.eval (fun k => a k) P ≠ 0}` satisfies
`IsOpen A ∧ Dense A ∧ IsConnected A` (directly serving `c87:aux:W6-good-generic`). -/
theorem mvPolynomial_compl_univ_open_dense_connected {N : ℕ}
    {P : MvPolynomial (Fin N) ℂ} (hP : P ≠ 0) :
    let A : Set (Cn N) := {a | MvPolynomial.eval (fun k => a k) P ≠ 0}
    IsOpen A ∧ Dense A ∧ IsConnected A := by
  have h := mvPolynomial_zero_set_compl_open_dense_connected isOpen_univ isConnected_univ hP
  have hA_eq : {a : Cn N | MvPolynomial.eval (fun k => a k) P ≠ 0} =
      {a ∈ (Set.univ : Set (Cn N)) | MvPolynomial.eval (fun k => a k) P ≠ 0} := by
    ext a; simp
  rw [hA_eq]
  refine ⟨h.1, ?_, h.2.2⟩
  exact dense_iff_closure_eq.mpr (Set.eq_univ_of_univ_subset h.2.1)

end HolomorphicZeroSetComplement

end Catlin.Standard.Holomorphic

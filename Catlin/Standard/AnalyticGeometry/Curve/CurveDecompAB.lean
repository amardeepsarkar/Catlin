import Catlin.Standard.AnalyticGeometry.Curve.PuiseuxNorm

/-!
# Catlin.Standard.AnalyticGeometry.Curve.CurveDecompAB

Pairwise `{0}`-intersection of distinct irreducible `1`-dimensional analytic germs, disc-rescaled
Puiseux normalizations, and full assembly of `Catlin.Cited.curveGerm_core_ab`.

Supporting infrastructure for `pf-p10-curve-decompAB` and `rm-curveGerm_core_ab`.

## Main declarations

* `inter_eq_ofSet_singleton_zero_of_ne_irred_dim_one`: distinct irreducible `1`-dimensional germs
  intersect in `SetGerm.ofSet {0}`.
* `rescale_isHomeoNhdOfZero_of_eta`: rescaling `β₀` by `η ∈ (0, 1]` preserves `IsHomeoNhdOfZero`
  and the underlying germ.
* `curveGerm_core_ab_std` (target of `pf-p10-curve-decompAB` and `rm-curveGerm_core_ab`).
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology BigOperators
open Catlin Catlin.C87.W6
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.CurveGerm
open Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp
open Catlin.Standard.AnalyticGeometry.Germs.DimDrop
open Catlin.Standard.AnalyticGeometry.Curve.IrredCurveCover
open Catlin.Standard.AnalyticGeometry.Curve.PuiseuxNorm

namespace Catlin.Standard.AnalyticGeometry.Curve.CurveDecompAB

/-! ### 1. Pairwise germ intersection and Puiseux disc rescaling -/

/-- Distinct irreducible `1`-dimensional analytic germs `C₁ ≠ C₂` satisfy `C₁ ⊓ C₂ = {0}`. -/
theorem inter_eq_ofSet_singleton_zero_of_ne_irred_dim_one {n : ℕ} {C₁ C₂ : SetGerm0 n}
    (hC₁ : C₁.IsIrreducibleAnalyticGerm) (hC₂ : C₂.IsIrreducibleAnalyticGerm)
    (hdim₁ : C₁.dimWithBot = (1 : WithBot ℕ)) (hdim₂ : C₂.dimWithBot = (1 : WithBot ℕ))
    (hne : C₁ ≠ C₂) :
    C₁ ⊓ C₂ = SetGerm.ofSet {(0 : Cn n)} := by
  let W : SetGerm0 n := C₁ ⊓ C₂
  have hW_ana : W.IsAnalyticGerm := hC₁.1.inf hC₂.1
  have h0_le_C₁ : SetGerm.ofSet {(0 : Cn n)} ≤ C₁ :=
    mem_base_ofSet_singleton_le hC₁.1 hC₁.2.1
  have h0_le_C₂ : SetGerm.ofSet {(0 : Cn n)} ≤ C₂ :=
    mem_base_ofSet_singleton_le hC₂.1 hC₂.2.1
  have h0_le_W : SetGerm.ofSet {(0 : Cn n)} ≤ W := le_inf h0_le_C₁ h0_le_C₂
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hmem : (⊥ : SetGerm0 n).MemBase := by
      rw [← hbot]
      exact SetGerm.le_memBase h0_le_W (by simp)
    rw [← SetGerm.ofSet_empty, SetGerm.memBase_ofSet] at hmem
    exact hmem
  have hW_lt : W < C₁ := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    have hC₁_le_C₂ : C₁ ≤ C₂ := heq ▸ inf_le_right
    have hC₁_lt_C₂ : C₁ < C₂ := lt_of_le_of_ne hC₁_le_C₂ hne
    have hdim_lt := analyticGerms_core_dimDrop_std hC₂ hC₁.1 hC₁_lt_C₂
    rw [hdim₁, hdim₂] at hdim_lt
    exact lt_irrefl _ hdim_lt
  have hW_dim_lt : W.dimWithBot < (1 : WithBot ℕ) := by
    rw [← hdim₁]
    exact analyticGerms_core_dimDrop_std hC₁ hW_ana hW_lt
  have h0_ana : (SetGerm.ofSet {(0 : Cn n)} : SetGerm0 n).IsAnalyticGerm := by
    have h0eq : ({(0 : Cn n)} : Set (Cn n)) = ((⊥ : Submodule ℂ (Cn n)) : Set (Cn n)) := by simp
    rw [h0eq]
    exact SetGerm.isAnalyticGerm_submodule ⊥
  have h0_le_dim : (0 : WithBot ℕ) ≤ W.dimWithBot := by
    rw [← dimWithBot_ofSet_singleton_zero n]
    exact dimWithBot_mono_of_isAnalyticGerm h0_ana hW_ana h0_le_W
  obtain ⟨_, _, _, hW_ne_bot_dim⟩ := analyticGerms_core_decomp_std W hW_ana
  have hW_dim_ne : W.dimWithBot ≠ ⊥ := hW_ne_bot_dim hW_ne
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hW_dim_ne
  have hm_eq : m = 0 := by
    have hm0 : 0 ≤ m := WithBot.coe_le_coe.mp (hm.symm ▸ h0_le_dim)
    have hm1 : m < 1 := WithBot.coe_lt_coe.mp (hm.symm ▸ hW_dim_lt)
    omega
  have hW_dim : W.dimWithBot = (0 : WithBot ℕ) := by
    rw [← hm, hm_eq]
    rfl
  exact eq_ofSet_singleton_zero_of_dimWithBot_eq_zero hW_ana hW_ne hW_dim

/-- Rescaling a Puiseux normalization `β₀` by `η ∈ (0, 1]` preserves holomorphy, `β 0 = 0`, germ
equality, and `IsHomeoNhdOfZero` onto `β₀ '' disc η`. -/
theorem rescale_isHomeoNhdOfZero_of_eta {n : ℕ} {R₀ : Set (Cn n)} {β₀ : ℂ → Cn n}
    (hhomeo : IsHomeoNhdOfZero R₀ β₀) (himg : β₀ '' disc 1 = R₀)
    (hdiff : DifferentiableOn ℂ β₀ (disc 1)) (h0 : β₀ 0 = 0)
    {η : ℝ} (hη_pos : 0 < η) (hη_le : η ≤ 1) :
    let β : ℂ → Cn n := fun t => β₀ ((η : ℂ) * t)
    let R : Set (Cn n) := β '' disc 1
    DifferentiableOn ℂ β (disc 1) ∧
    β 0 = 0 ∧
    (SetGerm.ofSet R : SetGerm0 n) = SetGerm.ofSet R₀ ∧
    IsHomeoNhdOfZero R β ∧
    R = β₀ '' disc η := by
  have _ := himg
  intro β R
  have hηc_ne : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη_pos.ne'
  have hηc_norm : ‖(η : ℂ)‖ = η := by
    rw [Complex.norm_real, Real.norm_of_nonneg hη_pos.le]
  have hscale_img : (fun t : ℂ => (η : ℂ) * t) '' disc 1 = disc η := by
    ext ζ
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [disc, Metric.mem_ball, dist_zero_right] at ht ⊢
      rw [norm_mul, hηc_norm]
      calc
        η * ‖t‖ < η * 1 := mul_lt_mul_of_pos_left ht hη_pos
        _ = η := mul_one η
    · intro hζ
      refine ⟨ζ / (η : ℂ), ?_, mul_div_cancel₀ ζ hηc_ne⟩
      rw [disc, Metric.mem_ball, dist_zero_right] at hζ ⊢
      rw [norm_div, hηc_norm]
      exact (div_lt_one hη_pos).mpr hζ
  have hR_eq : R = β₀ '' disc η := by
    change (β₀ ∘ fun t : ℂ => (η : ℂ) * t) '' disc 1 = β₀ '' disc η
    rw [Set.image_comp, hscale_img]
  have hmaps_disc1 : Set.MapsTo (fun t : ℂ => (η : ℂ) * t) (disc 1) (disc 1) := by
    intro t ht
    have hmem : (η : ℂ) * t ∈ disc η := hscale_img ▸ ⟨t, ht, rfl⟩
    exact Metric.ball_subset_ball hη_le hmem
  have hscale_diff : DifferentiableOn ℂ (fun t : ℂ => (η : ℂ) * t) (disc 1) :=
    ((differentiable_const (η : ℂ)).mul differentiable_id).differentiableOn
  have hβ_diff : DifferentiableOn ℂ β (disc 1) := hdiff.comp hscale_diff hmaps_disc1
  have hβ_0 : β 0 = 0 := by
    dsimp only [β]
    rw [mul_zero, h0]
  have hR_germ : (SetGerm.ofSet R : SetGerm0 n) = SetGerm.ofSet R₀ := by
    rw [hR_eq]
    exact hhomeo.ofSet_image_disc h0 hη_pos hη_le
  have hβ_inj : Set.InjOn β (disc 1) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have heq' := hhomeo.injOn (hmaps_disc1 ht₁) (hmaps_disc1 ht₂) heq
    exact mul_left_cancel₀ hηc_ne heq'
  have hβ_inv_cont : ContinuousOn (Function.invFunOn β (disc 1)) (β '' disc 1) := by
    let g : Cn n → ℂ := fun z => (η : ℂ)⁻¹ * Function.invFunOn β₀ (disc 1) z
    have hg_cont : ContinuousOn g (β₀ '' disc 1) :=
      continuousOn_const.mul hhomeo.continuousOn_inv
    have hsub_img : β '' disc 1 ⊆ β₀ '' disc 1 := by
      change R ⊆ β₀ '' disc 1
      rw [hR_eq]
      exact Set.image_mono (Metric.ball_subset_ball hη_le)
    refine (hg_cont.mono hsub_img).congr ?_
    rintro z ⟨t, ht, rfl⟩
    have hleft : Function.invFunOn β (disc 1) (β t) = t :=
      hβ_inj.bijOn_image.invOn_invFunOn.1 ht
    have hleft₀ : Function.invFunOn β₀ (disc 1) (β₀ ((η : ℂ) * t)) = (η : ℂ) * t :=
      hhomeo.injOn.bijOn_image.invOn_invFunOn.1 (hmaps_disc1 ht)
    rw [hleft]
    dsimp only [g, β]
    rw [hleft₀, inv_mul_cancel_left₀ hηc_ne]
  have hβ_homeo : IsHomeoNhdOfZero R β :=
    { injOn := hβ_inj
      continuousOn := hβ_diff.continuousOn
      continuousOn_inv := hβ_inv_cont
      image_subset := Set.Subset.rfl
      exists_nhd_subset := ⟨Set.univ, isOpen_univ, Set.mem_univ 0, Set.inter_subset_left⟩ }
  exact ⟨hβ_diff, hβ_0, hR_germ, hβ_homeo, hR_eq⟩

/-! ### 2. Full `(a) + (b)` curve-germ assembly -/

/-- Full curve-germ decomposition and normalization core (`pf-p10-curve-decompAB` &
`rm-curveGerm_core_ab` target, matching `Catlin.Cited.curveGerm_core_ab`). -/
theorem curveGerm_core_ab_std :
    ∀ {n : ℕ} {X : SetGerm0 n}, X.IsAnalyticGerm →
      (∀ C ∈ X.irredComponents, C.dimWithBot = (1 : WithBot ℕ)) →
      ∃ (P : ℕ) (C_comp : Fin P → SetGerm0 n)
        (repX : Set (Cn n)) (repComp : Fin P → Set (Cn n))
        (β : Fin P → ℂ → Cn n),
        (Set.range C_comp = X.irredComponents ∧
          Function.Injective C_comp ∧
          X = Finset.univ.sup C_comp ∧
          SetGerm.ofSet repX = X ∧
          (∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j) ∧
          repX = ⋃ j : Fin P, repComp j ∧
          (∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)})) ∧
        (∀ j : Fin P,
          DifferentiableOn ℂ (β j) (disc 1) ∧
          β j 0 = 0 ∧
          IsHomeoNhdOfZero (repComp j) (β j)) := by
  classical
  intro n X hX hdim1
  obtain ⟨hfin, hX_sup, _, _⟩ := analyticGerms_core_decomp_std X hX
  let P : ℕ := hfin.toFinset.card
  let e : Fin P ≃ hfin.toFinset :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe hfin.toFinset)).symm
  let C_comp : Fin P → SetGerm0 n := fun j => (e j).1
  have hC_range : Set.range C_comp = X.irredComponents := by
    ext C
    simp only [Set.mem_range, C_comp]
    constructor
    · rintro ⟨j, rfl⟩
      exact hfin.mem_toFinset.mp (e j).2
    · intro hC
      refine ⟨e.symm ⟨C, hfin.mem_toFinset.mpr hC⟩, ?_⟩
      simp
  have hC_inj : Function.Injective C_comp := fun i j hij => e.injective (Subtype.ext hij)
  have hC_sup : X = Finset.univ.sup C_comp := by
    rw [hX_sup]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun C hC => ?_
      have hC_eq : C = C_comp (e.symm ⟨C, hC⟩) := by simp [C_comp]
      rw [hC_eq]
      exact Finset.le_sup (f := C_comp) (Finset.mem_univ (e.symm ⟨C, hC⟩))
    · refine Finset.sup_le fun j _ => ?_
      exact Finset.le_sup (f := id) (e j).2
  by_cases hP : P = 0
  · have hEmpty : ∀ j : Fin P, False := fun j => Nat.not_lt_zero j.1 (hP ▸ j.2)
    have hUnivEmpty : (Finset.univ : Finset (Fin P)) = ∅ := by
      ext j
      simp only [Finset.mem_univ, Finset.notMem_empty, iff_false]
      exact (hEmpty j).elim
    have hX_bot : X = ⊥ := by
      rw [hC_sup, hUnivEmpty, Finset.sup_empty]
    let repComp0 : Fin P → Set (Cn n) := fun j => (hEmpty j).elim
    let β0 : Fin P → ℂ → Cn n := fun j => (hEmpty j).elim
    refine ⟨P, C_comp, ∅, repComp0, β0,
      ⟨hC_range, hC_inj, hC_sup, ?_, fun j => (hEmpty j).elim, ?_, fun i => (hEmpty i).elim⟩,
      fun j => (hEmpty j).elim⟩
    · rw [SetGerm.ofSet_empty, hX_bot]
    · ext z
      simp only [Set.mem_empty_iff_false, Set.mem_iUnion, false_iff, not_exists]
      intro j
      exact (hEmpty j).elim
  · have hP_pos : 0 < P := Nat.pos_of_ne_zero hP
    have hcomp_props : ∀ j : Fin P,
        (C_comp j).IsIrreducibleAnalyticGerm ∧ (C_comp j).dimWithBot = (1 : WithBot ℕ) := by
      intro j
      have hj_mem : C_comp j ∈ X.irredComponents := hC_range ▸ Set.mem_range_self j
      exact ⟨hj_mem.1, hdim1 (C_comp j) hj_mem⟩
    have hpuiseux : ∀ j : Fin P, ∃ (R₀ : Set (Cn n)) (β₀ : ℂ → Cn n),
        SetGerm.ofSet R₀ = C_comp j ∧
        DifferentiableOn ℂ β₀ (disc 1) ∧
        β₀ 0 = 0 ∧
        β₀ '' disc 1 = R₀ ∧
        IsHomeoNhdOfZero R₀ β₀ := fun j =>
      irred_curve_puiseux_norm (hcomp_props j).1 (hcomp_props j).2
    choose R₀ β₀ hR₀_germ hβ₀_diff hβ₀_0 hβ₀_img hβ₀_homeo using hpuiseux
    have hpair_ball : ∀ p : Fin P × Fin P, ∃ r : ℝ, 0 < r ∧
        (p.1 ≠ p.2 → (R₀ p.1 ∩ R₀ p.2) ∩ Metric.ball (0 : Cn n) r ⊆ {(0 : Cn n)}) := by
      intro p
      by_cases hp : p.1 = p.2
      · exact ⟨1, zero_lt_one, fun hne => absurd hp hne⟩
      · have hinter : C_comp p.1 ⊓ C_comp p.2 = SetGerm.ofSet {(0 : Cn n)} :=
          inter_eq_ofSet_singleton_zero_of_ne_irred_dim_one
            (hcomp_props p.1).1 (hcomp_props p.2).1
            (hcomp_props p.1).2 (hcomp_props p.2).2 (hC_inj.ne hp)
        have hgerm_eq : (SetGerm.ofSet (R₀ p.1 ∩ R₀ p.2) : SetGerm0 n) =
            SetGerm.ofSet {(0 : Cn n)} := by
          rw [SetGerm.ofSet_inter, hR₀_germ p.1, hR₀_germ p.2, hinter]
        obtain ⟨U, hUo, h0U, hRU⟩ := SetGerm.ofSet_eq_iff_nhd.mp hgerm_eq
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp (hUo.mem_nhds h0U)
        refine ⟨r, hr_pos, fun _ z hz => ?_⟩
        have hzU : z ∈ (R₀ p.1 ∩ R₀ p.2) ∩ U := ⟨hz.1, hr_sub hz.2⟩
        rw [hRU] at hzU
        exact hzU.1
    choose ρ hρ_pos hρ_sub using hpair_ball
    let hpair_ne : (Finset.univ : Finset (Fin P × Fin P)).Nonempty :=
      ⟨(⟨0, hP_pos⟩, ⟨0, hP_pos⟩), Finset.mem_univ _⟩
    let ρ_min : ℝ := (Finset.univ : Finset (Fin P × Fin P)).inf' hpair_ne ρ
    have hρ_min_pos : 0 < ρ_min :=
      (Finset.lt_inf'_iff hpair_ne).mpr fun p _ => hρ_pos p
    have hρ_min_le : ∀ p : Fin P × Fin P, ρ_min ≤ ρ p := fun p =>
      Finset.inf'_le ρ (Finset.mem_univ p)
    have heta_ex : ∀ j : Fin P, ∃ η : ℝ,
        0 < η ∧ η ≤ 1 ∧ Set.MapsTo (β₀ j) (disc η) (Metric.ball (0 : Cn n) ρ_min) := fun j =>
      exists_disc_mapsTo_of_continuousOn zero_lt_one (hβ₀_diff j).continuousOn (hβ₀_0 j)
        Metric.isOpen_ball (Metric.mem_ball_self hρ_min_pos)
    choose η hη_pos hη_le hη_maps using heta_ex
    let β : Fin P → ℂ → Cn n := fun j t => β₀ j ((η j : ℂ) * t)
    let repComp : Fin P → Set (Cn n) := fun j => β j '' disc 1
    let repX : Set (Cn n) := ⋃ j : Fin P, repComp j
    have hrescaled : ∀ j : Fin P,
        DifferentiableOn ℂ (β j) (disc 1) ∧
        β j 0 = 0 ∧
        (SetGerm.ofSet (repComp j) : SetGerm0 n) = SetGerm.ofSet (R₀ j) ∧
        IsHomeoNhdOfZero (repComp j) (β j) ∧
        repComp j = β₀ j '' disc (η j) := fun j =>
      rescale_isHomeoNhdOfZero_of_eta (hβ₀_homeo j) (hβ₀_img j) (hβ₀_diff j) (hβ₀_0 j)
        (hη_pos j) (hη_le j)
    have hrep_germ : ∀ j : Fin P, SetGerm.ofSet (repComp j) = C_comp j := fun j =>
      (hrescaled j).2.2.1.trans (hR₀_germ j)
    have hrepX_germ : SetGerm.ofSet repX = X := by
      change SetGerm.ofSet (⋃ j : Fin P, repComp j) = X
      rw [← ofSet_iUnion_fin, hC_sup]
      exact Finset.sup_congr rfl fun j _ => hrep_germ j
    have hinter_eq : ∀ i j : Fin P, i ≠ j → repComp i ∩ repComp j = {(0 : Cn n)} := by
      intro i j hij
      ext z
      constructor
      · rintro ⟨hzi, hzj⟩
        rw [(hrescaled i).2.2.2.2] at hzi
        rw [(hrescaled j).2.2.2.2] at hzj
        obtain ⟨ζᵢ, hζᵢ, rfl⟩ := hzi
        have hz_Ri : β₀ i ζᵢ ∈ R₀ i :=
          hβ₀_img i ▸ ⟨ζᵢ, Metric.ball_subset_ball (hη_le i) hζᵢ, rfl⟩
        have hz_Rj : β₀ i ζᵢ ∈ R₀ j := by
          obtain ⟨ζⱼ, hζⱼ, hζeq⟩ := hzj
          rw [← hζeq]
          exact hβ₀_img j ▸ ⟨ζⱼ, Metric.ball_subset_ball (hη_le j) hζⱼ, rfl⟩
        have hz_ball_min : β₀ i ζᵢ ∈ Metric.ball (0 : Cn n) ρ_min := hη_maps i hζᵢ
        have hz_ball : β₀ i ζᵢ ∈ Metric.ball (0 : Cn n) (ρ (i, j)) :=
          Metric.ball_subset_ball (hρ_min_le (i, j)) hz_ball_min
        exact hρ_sub (i, j) hij ⟨⟨hz_Ri, hz_Rj⟩, hz_ball⟩
      · rintro rfl
        exact ⟨⟨0, zero_mem_disc.mpr zero_lt_one, (hrescaled i).2.1⟩,
          ⟨0, zero_mem_disc.mpr zero_lt_one, (hrescaled j).2.1⟩⟩
    refine ⟨P, C_comp, repX, repComp, β,
      ⟨hC_range, hC_inj, hC_sup, hrepX_germ, hrep_germ, rfl, hinter_eq⟩,
      fun j => ⟨(hrescaled j).1, (hrescaled j).2.1, (hrescaled j).2.2.2.1⟩⟩

end Catlin.Standard.AnalyticGeometry.Curve.CurveDecompAB

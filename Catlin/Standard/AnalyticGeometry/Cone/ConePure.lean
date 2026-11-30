import Mathlib
import Catlin.Standard.AnalyticGeometry.Cone.ConeDimEq
import Catlin.Standard.Holomorphic.ImplicitFunctionHolomorphic

/-!
# Catlin.Standard.AnalyticGeometry.Cone.ConePure

Purity preservation for the Whitney tangent cone (`V.IsPureVarietyGerm q → IsPureAlgSet q (C₀ V)`)
via hyperplane slicing, affine blow-up strict components, and `PureCoverAssembly` lifting.

Supporting infrastructure for `pf-p10-cone-pure` and `TangentConeCore`.

## Main declarations

* `tangentCone_dimWithBot_at_pt_le_zero`, `exists_manifold_pt_of_cone_not_pure`:
  non-pure component extraction on a homogeneous algebraic cone.
* `combine1`, `slice_isComplexManifoldAt_of_cone`, `exists_cle_slice_inter_coord_eq_zero`:
  hyperplane slice `z₀ = 1` manifold chart and adapted linear coordinates.
* `strictBlowup_of_irred_mem_e0`, `tangentCone_isPureAlgSet_of_isIrreducible`:
  strict blow-up component at `e₀` and purity for irreducible analytic germs.
* `isPureAlgSet_finset_union`, `tangentCone_pure_of_pure` (target of `pf-p10-cone-pure`):
  finite-union purity assembly for pure `q`-dimensional analytic germs.
-/

set_option autoImplicit false

open scoped ContDiff ComplexConjugate ENNReal Topology Polynomial BigOperators
open Catlin Catlin.C87.W6 Catlin.Standard.Holomorphic
open Catlin.Standard.AnalyticGeometry.TangentCone
open Catlin.Standard.AnalyticGeometry.AnalyticGerms
open Catlin.Standard.AnalyticGeometry.AnalyticCover
open Catlin.Standard.AnalyticGeometry.Weierstrass.PolydiscSeries
open Catlin.Standard.AnalyticGeometry.Weierstrass.WeierstrassPrep
open Catlin.Standard.AnalyticGeometry.Germs.PrimeParam
open Catlin.Standard.AnalyticGeometry.Germs.RuckertNullstellensatz
open Catlin.Standard.AnalyticGeometry.Germs.SmoothLocus
open Catlin.Standard.AnalyticGeometry.Germs.IrredDecomp
open Catlin.Standard.AnalyticGeometry.Germs.DimDrop
open Catlin.Standard.AnalyticGeometry.Cover.PureCoverAssembly
open Catlin.Standard.AnalyticGeometry.LengthFormula
open Catlin.Standard.AnalyticGeometry.Cone.InitialFormIdeal
open Catlin.Standard.AnalyticGeometry.Cone.ConeDimEq

namespace Catlin.Standard.AnalyticGeometry.Cone.ConePure

/-! ### Private helpers -/

private theorem subBase_mono {n : ℕ} {z₀ : Cn n} {V₁ V₂ : SetGerm n z₀} (h : V₁ ≤ V₂) :
    V₁.subBase ≤ V₂.subBase := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change (SetGerm.ofSet X₁ : SetGerm n z₀).subBase ≤ (SetGerm.ofSet X₂ : SetGerm n z₀).subBase
      rw [SetGerm.subBase_ofSet, SetGerm.subBase_ofSet, SetGerm.ofSet_le_iff]
      have hc : Continuous (fun w : Cn n => z₀ + w) :=
        (continuous_const (y := z₀)).add continuous_id
      have ht : Filter.Tendsto (fun w : Cn n => z₀ + w) (𝓝 (0 : Cn n)) (𝓝 z₀) := by
        simpa using (hc.continuousAt (x := (0 : Cn n))).tendsto
      exact ht.eventually h

private theorem addBase_mono {n : ℕ} (z₀ : Cn n) {V₁ V₂ : SetGerm0 n} (h : V₁ ≤ V₂) :
    SetGerm.addBase z₀ V₁ ≤ SetGerm.addBase z₀ V₂ := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.addBase z₀ (SetGerm.ofSet X₁) ≤ SetGerm.addBase z₀ (SetGerm.ofSet X₂)
      rw [SetGerm.addBase_ofSet, SetGerm.addBase_ofSet, SetGerm.ofSet_le_iff]
      have hc : Continuous (fun z : Cn n => z - z₀) :=
        continuous_id.sub (continuous_const (y := z₀))
      have ht : Filter.Tendsto (fun z : Cn n => z - z₀) (𝓝 z₀) (𝓝 (0 : Cn n)) := by
        simpa using (hc.continuousAt (x := z₀)).tendsto
      exact ht.eventually h

@[simp] private theorem subBase_bot {n : ℕ} {z₀ : Cn n} :
    (⊥ : SetGerm n z₀).subBase = ⊥ := by
  change (SetGerm.ofSet (∅ : Set (Cn n)) : SetGerm n z₀).subBase = SetGerm.ofSet ∅
  rw [SetGerm.subBase_ofSet]
  rfl

@[simp] private theorem addBase_bot {n : ℕ} (z₀ : Cn n) :
    SetGerm.addBase z₀ (⊥ : SetGerm0 n) = ⊥ := by
  change SetGerm.addBase z₀ (SetGerm.ofSet (∅ : Set (Cn n))) = SetGerm.ofSet ∅
  rw [SetGerm.addBase_ofSet]
  rfl

@[simp] private theorem subBase_sup {n : ℕ} {z₀ : Cn n} (V₁ V₂ : SetGerm n z₀) :
    (V₁ ⊔ V₂).subBase = V₁.subBase ⊔ V₂.subBase := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change (SetGerm.ofSet (X₁ ∪ X₂) : SetGerm n z₀).subBase =
        (SetGerm.ofSet X₁ : SetGerm n z₀).subBase ⊔ (SetGerm.ofSet X₂ : SetGerm n z₀).subBase
      rw [SetGerm.subBase_ofSet, SetGerm.subBase_ofSet, SetGerm.subBase_ofSet, ← SetGerm.ofSet_union]
      rfl

@[simp] private theorem addBase_sup {n : ℕ} (z₀ : Cn n) (V₁ V₂ : SetGerm0 n) :
    SetGerm.addBase z₀ (V₁ ⊔ V₂) = SetGerm.addBase z₀ V₁ ⊔ SetGerm.addBase z₀ V₂ := by
  induction V₁ using Quotient.inductionOn' with
  | h X₁ =>
    induction V₂ using Quotient.inductionOn' with
    | h X₂ =>
      change SetGerm.addBase z₀ (SetGerm.ofSet (X₁ ∪ X₂)) =
        SetGerm.addBase z₀ (SetGerm.ofSet X₁) ⊔ SetGerm.addBase z₀ (SetGerm.ofSet X₂)
      rw [SetGerm.addBase_ofSet, SetGerm.addBase_ofSet, SetGerm.addBase_ofSet, ← SetGerm.ofSet_union]
      rfl

private theorem isAnalyticGerm_addBase_iff {n : ℕ} (z₀ : Cn n) (V₀ : SetGerm0 n) :
    (SetGerm.addBase z₀ V₀).IsAnalyticGerm ↔ V₀.IsAnalyticGerm := by
  rw [← SetGerm.isAnalyticGerm_subBase_iff, SetGerm.subBase_addBase]

private theorem isIrreducibleAnalyticGerm_subBase_iff {n : ℕ} {z₀ : Cn n} (V : SetGerm n z₀) :
    V.subBase.IsIrreducibleAnalyticGerm ↔ V.IsIrreducibleAnalyticGerm := by
  constructor
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨SetGerm.isAnalyticGerm_subBase_iff.mp hana, ?_, ?_⟩
    · intro hbot
      apply hne
      rw [hbot, subBase_bot]
    · intro V₁ V₂ hV₁ hV₂ hunion
      have hunion' : V.subBase = V₁.subBase ⊔ V₂.subBase := by
        rw [← subBase_sup, hunion]
      rcases hirr V₁.subBase V₂.subBase
          (SetGerm.isAnalyticGerm_subBase_iff.mpr hV₁)
          (SetGerm.isAnalyticGerm_subBase_iff.mpr hV₂) hunion' with h1 | h2
      · left
        have h := congrArg (SetGerm.addBase z₀) h1
        simpa using h
      · right
        have h := congrArg (SetGerm.addBase z₀) h2
        simpa using h
  · rintro ⟨hana, hne, hirr⟩
    refine ⟨SetGerm.isAnalyticGerm_subBase_iff.mpr hana, ?_, ?_⟩
    · intro hbot
      apply hne
      have h := congrArg (SetGerm.addBase z₀) hbot
      simpa using h
    · intro W₁ W₂ hW₁ hW₂ hunion
      have hunion' : V = SetGerm.addBase z₀ W₁ ⊔ SetGerm.addBase z₀ W₂ := by
        rw [← addBase_sup, ← hunion, SetGerm.addBase_subBase]
      rcases hirr _ _
          ((isAnalyticGerm_addBase_iff z₀ W₁).mpr hW₁)
          ((isAnalyticGerm_addBase_iff z₀ W₂).mpr hW₂) hunion' with h1 | h2
      · left
        have h := congrArg SetGerm.subBase h1
        simpa using h
      · right
        have h := congrArg SetGerm.subBase h2
        simpa using h

private theorem mem_irredComponents_subBase_iff {n : ℕ} {z₀ : Cn n} {W V : SetGerm n z₀} :
    W ∈ V.irredComponents ↔ W.subBase ∈ V.subBase.irredComponents := by
  simp only [SetGerm.irredComponents, Set.mem_ofPred_eq, SetGerm.IsIrredCompOf]
  constructor
  · rintro ⟨hWirr, hWV, hmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_subBase_iff W).mpr hWirr, subBase_mono hWV, ?_⟩
    intro W' hW'irr hle1 hle2
    have hW'a : (SetGerm.addBase z₀ W').IsIrreducibleAnalyticGerm := by
      rwa [← isIrreducibleAnalyticGerm_subBase_iff, SetGerm.subBase_addBase]
    have h1 : W ≤ SetGerm.addBase z₀ W' := by
      simpa using addBase_mono z₀ hle1
    have h2 : SetGerm.addBase z₀ W' ≤ V := by
      simpa using addBase_mono z₀ hle2
    have heq := hmax _ hW'a h1 h2
    have hsub := congrArg SetGerm.subBase heq
    simpa using hsub
  · rintro ⟨hWirr, hWV, hmax⟩
    refine ⟨(isIrreducibleAnalyticGerm_subBase_iff W).mp hWirr, ?_, ?_⟩
    · simpa using addBase_mono z₀ hWV
    · intro W' hW'irr hle1 hle2
      have heq := hmax W'.subBase ((isIrreducibleAnalyticGerm_subBase_iff W').mpr hW'irr)
        (subBase_mono hle1) (subBase_mono hle2)
      have hadd := congrArg (SetGerm.addBase z₀) heq
      simpa using hadd

private theorem isPureVarietyGerm_subBase_iff {n q : ℕ} {z₀ : Cn n} (V : SetGerm n z₀) :
    V.subBase.IsPureVarietyGerm q ↔ V.IsPureVarietyGerm q := by
  constructor
  · rintro ⟨hvar, hcomps⟩
    refine ⟨(SetGerm.isVarietyGerm_subBase_iff V).mp hvar, fun W hW => ?_⟩
    rw [← SetGerm.dimWithBot_subBase W]
    exact hcomps W.subBase (mem_irredComponents_subBase_iff.mp hW)
  · rintro ⟨hvar, hcomps⟩
    refine ⟨(SetGerm.isVarietyGerm_subBase_iff V).mpr hvar, fun W hW => ?_⟩
    have hW' : SetGerm.addBase z₀ W ∈ V.irredComponents := by
      rw [mem_irredComponents_subBase_iff, SetGerm.subBase_addBase]
      exact hW
    have h1 := hcomps _ hW'
    rwa [← SetGerm.dimWithBot_subBase (SetGerm.addBase z₀ W), SetGerm.subBase_addBase] at h1

private theorem dimWithBot_at_pt_le_zero_of_isHomogAlgSet {n : ℕ} {X : Set (Cn n)}
    (hX : IsHomogAlgSet X) (w : Cn n) :
    (SetGerm.ofSet X : SetGerm n w).dimWithBot ≤ (SetGerm.ofSet X : SetGerm0 n).dimWithBot := by
  unfold SetGerm.dimWithBot
  refine csSup_le' ?_
  rintro _ ⟨d, hd, rfl⟩
  change (SetGerm.ofSet X : SetGerm n w).HasDimNear d at hd
  refine le_csSup ⟨(n : WithBot ℕ), ?_⟩ ⟨d, ?_, rfl⟩
  · rintro _ ⟨d', hd', rfl⟩
    change (SetGerm.ofSet X : SetGerm0 n).HasDimNear d' at hd'
    exact WithBot.coe_le_coe.mpr hd'.le_ambient
  · change (SetGerm.ofSet X : SetGerm0 n).HasDimNear d
    rw [SetGerm.hasDimNear_ofSet] at hd ⊢
    intro U₀ hU₀o h0U₀
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU₀o 0 h0U₀
    obtain ⟨p, ⟨hpX, _⟩, hman_p⟩ := hd Set.univ isOpen_univ (Set.mem_univ w)
    by_cases hp0 : p = 0
    · subst hp0
      exact ⟨0, ⟨hpX, h0U₀⟩, hman_p⟩
    · have hnp : 0 < ‖p‖ := norm_pos_iff.mpr hp0
      let c : ℂ := ((r / (2 * ‖p‖) : ℝ) : ℂ)
      have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      have hcp_ball : c • p ∈ Metric.ball (0 : Cn n) r := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity)]
        calc (r / (2 * ‖p‖)) * ‖p‖ = r / 2 := by field_simp
          _ < r := half_lt_self hr_pos
      exact ⟨c • p, ⟨hX.smul_mem c hpX, hr_sub hcp_ball⟩,
        IsComplexManifoldAt.smul_of_cone (fun c _ z hz => hX.smul_mem c hz) hc0 hman_p⟩

private theorem isComplexManifoldAt_translate {n d : ℕ} {X : Set (Cn n)} {w₀ u : Cn n}
    (h : IsComplexManifoldAt d {v : Cn n | w₀ + v ∈ X} u) :
    IsComplexManifoldAt d X (w₀ + u) := by
  obtain ⟨huX, W, O, φ, ψ, hWo, huW, hOo, hφ, hψ, himg, hleft⟩ := h
  refine ⟨huX, (fun z => z - w₀) ⁻¹' W, O, fun t => w₀ + φ t, fun z => ψ (z - w₀),
    hWo.preimage (continuous_id.sub continuous_const), by simpa using huW, hOo,
    ((differentiable_const w₀).add differentiable_id).differentiableOn.comp hφ (Set.mapsTo_univ _ _),
    hψ.comp ((differentiable_id.sub (differentiable_const w₀)).differentiableOn) (fun _ hz => hz),
    ?_, fun t ht => by simp [hleft t ht]⟩
  ext z
  constructor
  · rintro ⟨t, htO, rfl⟩
    have hφW : φ t ∈ {v : Cn n | w₀ + v ∈ X} ∩ W := himg ▸ ⟨t, htO, rfl⟩
    exact ⟨hφW.1, by simpa using hφW.2⟩
  · rintro ⟨hzX, hzW⟩
    have hmem : z - w₀ ∈ φ '' O := himg.symm ▸ ⟨by simpa using hzX, hzW⟩
    obtain ⟨t, htO, ht⟩ := hmem
    exact ⟨t, htO, by dsimp only; rw [ht, add_sub_cancel]⟩

private theorem exists_equiv_fin_of_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {ι : Type*} (b : Module.Basis ι K V) (hfin : Finite ι) {d : ℕ}
    (hd : Module.finrank K V = d) : Nonempty (Fin d ≃ ι) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcard : Fintype.card ι = d := by
    rw [← Module.finrank_eq_card_basis b, hd]
  exact ⟨(Fintype.equivFinOfCardEq hcard).symm⟩

/-! ### 1. Non-pure component extraction for cones -/

theorem tangentCone_dimWithBot_at_pt_le_zero {n : ℕ} {V : SetGerm0 n} (hV : V.IsAnalyticGerm)
    {w : Cn n} (hw : w ∈ C87.W6.tangentCone V) :
    (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm n w).dimWithBot ≤
      (SetGerm.ofSet (C87.W6.tangentCone V) : SetGerm0 n).dimWithBot := by
  let _ := hw
  exact dimWithBot_at_pt_le_zero_of_isHomogAlgSet (tangentCone_isHomogAlgSet hV) w

theorem exists_manifold_pt_of_cone_not_pure {n q : ℕ} {X : Set (Cn n)} (hX : IsHomogAlgSet X)
    (hX_dim : (SetGerm.ofSet X : SetGerm0 n).dimWithBot = (q : WithBot ℕ)) (hq : 1 ≤ q)
    {w₀ : Cn n} (hw₀ : w₀ ∈ X)
    (hnot : ¬ (SetGerm.ofSet X : SetGerm n w₀).IsPureVarietyGerm q) :
    ∃ (d : ℕ) (w₁ : Cn n), 1 ≤ d ∧ d < q ∧ w₁ ∈ X ∧ w₁ ≠ 0 ∧ IsComplexManifoldAt d X w₁ := by
  classical
  let V₀ : SetGerm0 n := (SetGerm.ofSet X : SetGerm n w₀).subBase
  have hV₀_ana : V₀.IsAnalyticGerm :=
    SetGerm.isAnalyticGerm_subBase_iff.mpr (hX.isAlgSet.isAnalyticGerm w₀)
  have hV₀_mem : V₀.MemBase := by
    change (SetGerm.ofSet {v : Cn n | w₀ + v ∈ X} : SetGerm0 n).MemBase
    simpa [SetGerm.memBase_ofSet] using hw₀
  have hV₀_ne : V₀ ≠ ⊥ := fun hbot => by
    rw [hbot] at hV₀_mem
    exact hV₀_mem
  obtain ⟨hfin, hsup, hdim_sup, _⟩ := analyticGerms_core_decomp_std V₀ hV₀_ana
  have hfin_ne : hfin.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sup_empty] at hsup
    exact hV₀_ne hsup
  have hnot₀ : ¬ V₀.IsPureVarietyGerm q :=
    mt (isPureVarietyGerm_subBase_iff (SetGerm.ofSet X : SetGerm n w₀)).mp hnot
  have hex_C : ∃ C ∈ hfin.toFinset, C.dimWithBot ≠ (q : WithBot ℕ) := by
    by_contra hall
    push Not at hall
    have hV₀_dim : V₀.dimWithBot = (q : WithBot ℕ) := by
      rw [hdim_sup]
      refine le_antisymm (Finset.sup_le fun C hC => (hall C hC).le) ?_
      obtain ⟨C₀, hC₀⟩ := hfin_ne
      calc (q : WithBot ℕ) = C₀.dimWithBot := (hall C₀ hC₀).symm
        _ ≤ hfin.toFinset.sup SetGerm.dimWithBot := Finset.le_sup (f := SetGerm.dimWithBot) hC₀
    apply hnot₀
    refine ⟨⟨hV₀_ana, hV₀_dim⟩, fun W hW => hall W (hfin.mem_toFinset.mpr hW)⟩
  obtain ⟨C, hC, hC_ne_q⟩ := hex_C
  have hC_comp : C ∈ V₀.irredComponents := hfin.mem_toFinset.mp hC
  have hC_irr : C.IsIrreducibleAnalyticGerm := hC_comp.1
  have hC_le : C.dimWithBot ≤ (q : WithBot ℕ) := by
    calc C.dimWithBot ≤ V₀.dimWithBot :=
          dimWithBot_mono_of_isAnalyticGerm hC_irr.1 hV₀_ana hC_comp.2.1
      _ = (SetGerm.ofSet X : SetGerm n w₀).dimWithBot := SetGerm.dimWithBot_subBase _
      _ ≤ (SetGerm.ofSet X : SetGerm0 n).dimWithBot := dimWithBot_at_pt_le_zero_of_isHomogAlgSet hX w₀
      _ = (q : WithBot ℕ) := hX_dim
  have hC_lt : C.dimWithBot < (q : WithBot ℕ) := lt_of_le_of_ne hC_le hC_ne_q
  have hC_ne_bot : C.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hC_irr).1
  let d : ℕ := C.dim
  have hC_dim : C.dimWithBot = (d : WithBot ℕ) := dimWithBot_eq_coe_dim_of_ne_bot hC_ne_bot
  have hdq : d < q := by
    rw [hC_dim] at hC_lt
    exact WithBot.coe_lt_coe.mp hC_lt
  have hd1 : 1 ≤ d := by
    by_contra hd0
    have hd_zero : d = 0 := Nat.eq_zero_of_not_pos (by omega)
    have hC_zero : C.dimWithBot = (0 : WithBot ℕ) := by rw [hC_dim, hd_zero]; rfl
    have hC_sing : C = SetGerm.ofSet {(0 : Cn n)} :=
      idealZeroGerm_eq_singleton_zero_of_irred_dim_zero hC_irr hC_zero
    by_cases hw₀0 : w₀ = 0
    · subst hw₀0
      have hV₀_eq : V₀ = (SetGerm.ofSet X : SetGerm0 n) := SetGerm.subBase_zero _
      have hV₀_dim : V₀.dimWithBot = (q : WithBot ℕ) := by rw [hV₀_eq, hX_dim]
      have hex_q : ∃ W' ∈ hfin.toFinset, ¬ W'.dimWithBot < (q : WithBot ℕ) := by
        by_contra hlt
        push Not at hlt
        have hsup_lt : hfin.toFinset.sup SetGerm.dimWithBot < (q : WithBot ℕ) :=
          (Finset.sup_lt_iff (WithBot.bot_lt_coe q)).mpr hlt
        rw [← hdim_sup, hV₀_dim] at hsup_lt
        exact lt_irrefl _ hsup_lt
      obtain ⟨W', hW', hW'_ge⟩ := hex_q
      have hW'_comp : W' ∈ V₀.irredComponents := hfin.mem_toFinset.mp hW'
      have hW'_le : W'.dimWithBot ≤ (q : WithBot ℕ) := by
        rw [← hV₀_dim]
        exact dimWithBot_mono_of_isAnalyticGerm hW'_comp.1.1 hV₀_ana hW'_comp.2.1
      have hW'_dim : W'.dimWithBot = (q : WithBot ℕ) := le_antisymm hW'_le (not_lt.mp hW'_ge)
      have hC_le_W' : C ≤ W' := by
        rw [hC_sing]
        exact mem_base_ofSet_singleton_le hW'_comp.1.1 hW'_comp.1.2.1
      have hCW' := hC_comp.2.2 W' hW'_comp.1 hC_le_W' hW'_comp.2.1
      rw [← hCW', hC_zero] at hW'_dim
      have h0q : (0 : ℕ) = q := WithBot.coe_eq_coe.mp hW'_dim
      omega
    · let S : Submodule ℂ (Cn n) := Submodule.span ℂ {w₀}
      have hS_le : (SetGerm.ofSet (S : Set (Cn n)) : SetGerm0 n) ≤ V₀ := by
        change (SetGerm.ofSet (S : Set (Cn n)) : SetGerm0 n) ≤
          SetGerm.ofSet {v : Cn n | w₀ + v ∈ X}
        rw [SetGerm.ofSet_le_iff]
        refine Filter.Eventually.of_forall fun v hv => ?_
        rw [SetLike.mem_coe, Submodule.mem_span_singleton] at hv
        obtain ⟨c, rfl⟩ := hv
        have heq : w₀ + c • w₀ = (1 + c) • w₀ := by rw [add_smul, one_smul]
        change w₀ + c • w₀ ∈ X
        rw [heq]
        exact hX.smul_mem (1 + c) hw₀
      have hS_irr := SetGerm.isIrreducibleAnalyticGerm_submodule S
      have hC_le_S : C ≤ SetGerm.ofSet (S : Set (Cn n)) := by
        rw [hC_sing]
        exact SetGerm.ofSet_mono (Set.singleton_subset_iff.mpr S.zero_mem)
      have hCS := hC_comp.2.2 _ hS_irr hC_le_S hS_le
      have hS_dim : (SetGerm.ofSet (S : Set (Cn n)) : SetGerm0 n).dimWithBot = (1 : WithBot ℕ) := by
        rw [SetGerm.dimWithBot_submodule, finrank_span_singleton hw₀0]
        rfl
      rw [← hCS, hC_zero] at hS_dim
      exact absurd (WithBot.coe_eq_coe.mp hS_dim) (by decide)
  let M_other : Finset (SetGerm0 n) := hfin.toFinset.erase C
  let A_other : SetGerm0 n := M_other.sup id
  have hA_ana : A_other.IsAnalyticGerm := isAnalyticGerm_finset_sup M_other id fun W hW =>
    (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hW)).1.1
  have hnot_le : ¬ (C ≤ A_other) :=
    irredComponents_irredundant hfin.toFinset (fun _ h => hfin.mem_toFinset.mp h) C hC
  obtain ⟨U_C, C_rep, h0U_C, ha_C, hC_eq⟩ := hC_irr.1
  obtain ⟨U_A, A_rep, h0U_A, ha_A, hA_eq⟩ := hA_ana
  have hV₀_eq_sup : V₀ = C ⊔ A_other := by
    rw [hsup, ← Finset.insert_erase hC, Finset.sup_insert]
    rfl
  let X₀ : Set (Cn n) := {v : Cn n | w₀ + v ∈ X}
  have hX₀_eq : (SetGerm.ofSet X₀ : SetGerm0 n) = SetGerm.ofSet (C_rep ∪ A_rep) := by
    change V₀ = SetGerm.ofSet C_rep ⊔ SetGerm.ofSet A_rep
    rw [hC_eq, hA_eq, hV₀_eq_sup]
  rw [SetGerm.ofSet_eq_iff_nhd] at hX₀_eq
  obtain ⟨U_eq, hU_eqo, h0U_eq, hX₀_nhd⟩ := hX₀_eq
  obtain ⟨_, hC_dense⟩ := isComplexManifoldAt_dense_of_isIrreducible hC_irr
  obtain ⟨U_sm, hU_smo, h0U_sm, hU_sm_dense⟩ := hC_dense C_rep hC_eq
  let U₁ : Set (Cn n) := U_C ∩ U_A ∩ U_eq ∩ U_sm
  have hU₁o : IsOpen U₁ := ((ha_C.1.inter ha_A.1).inter hU_eqo).inter hU_smo
  have h0U₁ : (0 : Cn n) ∈ U₁ := ⟨⟨⟨h0U_C, h0U_A⟩, h0U_eq⟩, h0U_sm⟩
  let U_open : Set (Cn n) := U₁ ∩ (closure A_rep)ᶜ
  have hU_open_o : IsOpen U_open := hU₁o.inter isClosed_closure.isOpen_compl
  have hU_open_sub : U_open ⊆ U₁ := Set.inter_subset_left
  have hU_open_eq : U_open = U₁ \ A_rep := by
    ext z
    simp only [U_open, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, and_congr_right_iff]
    intro hzU₁
    have hzUA : z ∈ U_A := hzU₁.1.1.2
    rw [not_iff_not]
    constructor
    · intro hcl
      have hz_int : z ∈ closure A_rep ∩ U_A := ⟨hcl, hzUA⟩
      rwa [isAnalyticSet_closure_inter ha_A] at hz_int
    · exact fun hzA => subset_closure hzA
  have h_nonempty : (C_rep ∩ U_open).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hnot_le
    rw [← hC_eq, ← hA_eq, SetGerm.ofSet_le_iff]
    refine Filter.eventually_of_mem (hU₁o.mem_nhds h0U₁) fun z hzU₁ hzC => ?_
    by_contra hzA
    have hz_in : z ∈ C_rep ∩ U_open := ⟨hzC, by rw [hU_open_eq]; exact ⟨hzU₁, hzA⟩⟩
    rw [hemp] at hz_in
    exact hz_in
  obtain ⟨u_star, hu_star_C, hu_star_open⟩ := h_nonempty
  have hu_star_cl : u_star ∈ closure {u ∈ C_rep ∩ U₁ | IsComplexManifoldAt d C_rep u} :=
    hU_sm_dense U₁ hU₁o h0U₁ (fun _ hu => hu.2) ⟨hu_star_C, hU_open_sub hu_star_open⟩
  obtain ⟨u', hu'_open, ⟨⟨_, _⟩, hu'_man⟩⟩ :=
    mem_closure_iff.mp hu_star_cl U_open hU_open_o hu_star_open
  have hCX₀_eq : C_rep ∩ U_open = X₀ ∩ U_open := by
    ext z
    simp only [Set.mem_inter_iff]
    refine and_congr_left fun hz_open => ?_
    have hzU₁ : z ∈ U₁ := hU_open_sub hz_open
    have hnotA : z ∉ A_rep := by
      rw [hU_open_eq] at hz_open
      exact hz_open.2
    have hmem_eq := Set.ext_iff.mp hX₀_nhd z
    simp only [Set.mem_inter_iff, Set.mem_union] at hmem_eq
    have hzU_eq : z ∈ U_eq := hzU₁.1.2
    constructor
    · intro hzC
      exact (hmem_eq.mpr ⟨Or.inl hzC, hzU_eq⟩).1
    · intro hzX₀
      rcases (hmem_eq.mp ⟨hzX₀, hzU_eq⟩).1 with hC' | hA'
      · exact hC'
      · exact False.elim (hnotA hA')
  have hman_X : IsComplexManifoldAt d X (w₀ + u') :=
    isComplexManifoldAt_translate (hu'_man.congr_nhd hU_open_o hu'_open hCX₀_eq)
  obtain ⟨hmem_X, W, O, φ, ψ, hWo, hwW, hOo, hφ, hψ, himg, hleft⟩ := hman_X
  have hw_im : w₀ + u' ∈ φ '' O := himg.symm ▸ ⟨hmem_X, hwW⟩
  obtain ⟨v₀, hv₀O, hv₀_eq⟩ := hw_im
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hOo v₀ hv₀O
  let i0 : Fin d := ⟨0, hd1⟩
  let v₁ : Cn d := v₀ + ((δ / 2 : ℝ) : ℂ) • Cn.e i0
  have hv₁_ball : v₁ ∈ Metric.ball v₀ δ := by
    rw [Metric.mem_ball, dist_eq_norm, show v₁ - v₀ = ((δ / 2 : ℝ) : ℂ) • Cn.e i0 by
      simp [v₁], norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      PiLp.norm_single, norm_one, mul_one]
    linarith
  have hv₁O : v₁ ∈ O := hδ_sub hv₁_ball
  have hv_ne : v₁ ≠ v₀ := by
    intro heq
    have hc : (v₁ - v₀) i0 = 0 := by rw [heq, sub_self]; rfl
    have hc' : (v₁ - v₀) i0 = ((δ / 2 : ℝ) : ℂ) := by
      simp [v₁, PiLp.smul_apply, smul_eq_mul]
    rw [hc'] at hc
    have h_half : δ / 2 = 0 := Complex.ofReal_eq_zero.mp hc
    linarith
  have hφ_ne : φ v₁ ≠ φ v₀ := fun heq => by
    apply hv_ne
    rw [← hleft v₁ hv₁O, ← hleft v₀ hv₀O, heq]
  have hφ_man : ∀ v ∈ O, IsComplexManifoldAt d X (φ v) := fun v hv =>
    ⟨(himg.subset ⟨v, hv, rfl⟩).1, W, O, φ, ψ, hWo, (himg.subset ⟨v, hv, rfl⟩).2,
      hOo, hφ, hψ, himg, hleft⟩
  by_cases h0 : φ v₀ = 0
  · refine ⟨d, φ v₁, hd1, hdq, (himg.subset ⟨v₁, hv₁O, rfl⟩).1, ?_, hφ_man v₁ hv₁O⟩
    rwa [← h0]
  · exact ⟨d, φ v₀, hd1, hdq, (himg.subset ⟨v₀, hv₀O, rfl⟩).1, h0, hφ_man v₀ hv₀O⟩

/-! ### 2. Hyperplane slice of a cone manifold and `Slice` coordinate adaptation -/

/-- Embed `(t, y) ∈ ℂ × Cn m` into `Cn (m + 1)`. -/
noncomputable def combine1 {m : ℕ} (t : ℂ) (y : Cn m) : Cn (m + 1) :=
  Cn.mk (Fin.cons t y)

private noncomputable def combine1CLM (m : ℕ) : ℂ × Cn m →L[ℂ] Cn (m + 1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => combine1 p.1 p.2
      map_add' := fun p q => by
        apply Cn.ext; intro k
        refine Fin.cases rfl (fun j => rfl) k
      map_smul' := fun c p => by
        apply Cn.ext; intro k
        refine Fin.cases (by simp [combine1]) (fun j => by simp [combine1]) k }

private theorem combine1_eq_clm {m : ℕ} (t : ℂ) (y : Cn m) :
    combine1 t y = combine1CLM m (t, y) := rfl

private theorem combine1_one_zero (m : ℕ) : combine1 (1 : ℂ) (0 : Cn m) = Cn.e 0 := by
  apply Cn.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [combine1]

private theorem combine1_smul_e0 {m : ℕ} (t : ℂ) :
    combine1 t (0 : Cn m) = t • (Cn.e 0 : Cn (m + 1)) := by
  apply Cn.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [combine1]

@[simp] private theorem combine1_zero_coord {m : ℕ} (t : ℂ) (y : Cn m) :
    (combine1 t y) 0 = t := rfl

@[simp] private theorem projRest_one_combine1 {m : ℕ} (t : ℂ) (y : Cn m) :
    projRest 1 (combine1 t y) = y := by
  apply Cn.ext
  intro j
  change (combine1 t y) ⟨1 + j.val, by omega⟩ = y j
  have hj : (⟨1 + j.val, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp [Nat.add_comm])
  rw [hj]
  rfl

private theorem combine1_projRest_of_zero_eq_one {m : ℕ} {z : Cn (m + 1)} (hz : z 0 = 1) :
    combine1 1 (projRest 1 z) = z := by
  apply Cn.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · simpa [combine1] using hz.symm
  · have hj : (⟨1 + j.val, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp [Nat.add_comm])
    change z ⟨1 + j.val, by omega⟩ = z j.succ
    rw [hj]

private noncomputable def swapCoord0 {s : ℕ} (i₀ : Fin (s + 1)) : Cn (s + 1) ≃L[ℂ] Cn (s + 1) :=
  let σ : Equiv.Perm (Fin (s + 1)) := Equiv.swap 0 i₀
  let P_lin : Cn (s + 1) →ₗ[ℂ] Cn (s + 1) :=
    { toFun := fun w => Cn.mk fun k => w (σ k)
      map_add' := fun _ _ => Cn.ext fun _ => rfl
      map_smul' := fun _ _ => Cn.ext fun _ => rfl }
  have hP_inv : P_lin.comp P_lin = LinearMap.id := by
    ext w k
    change w (σ (σ k)) = w k
    simp [σ]
  (LinearEquiv.ofLinearMap P_lin P_lin hP_inv hP_inv).toContinuousLinearEquiv

private theorem swapCoord0_apply_e0 {s : ℕ} (i₀ : Fin (s + 1)) :
    swapCoord0 i₀ (Cn.e 0) = Cn.e i₀ := by
  apply Cn.ext
  intro k
  change (Cn.e 0 : Cn (s + 1)) (Equiv.swap (0 : Fin (s + 1)) i₀ k) = (Cn.e i₀ : Cn (s + 1)) k
  rw [Cn.e_apply, Cn.e_apply]
  have hiff : Equiv.swap (0 : Fin (s + 1)) i₀ k = 0 ↔ k = i₀ := by
    constructor
    · intro h
      have h2 := congrArg (Equiv.swap (0 : Fin (s + 1)) i₀) h
      simpa using h2
    · rintro rfl
      exact Equiv.swap_apply_right _ _
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (hiff.mp h1))
  · exact False.elim (h1 (hiff.mpr h2))
  · rfl

private noncomputable def combine1Param (s : ℕ) : Cn 1 × Cn s →L[ℂ] Cn (s + 1) :=
  (combine1CLM s).comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).prodMap
    (ContinuousLinearMap.id ℂ (Cn s)))

private theorem slice_partial_deriv_ne_zero {m d : ℕ} {X : Set (Cn (m + 1))}
    (hcone : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    {W : Set (Cn (m + 1))} {O : Set (Cn d)} {φ : Cn d → Cn (m + 1)} {ψ : Cn (m + 1) → Cn d}
    (he0X : Cn.e 0 ∈ X) (hWo : IsOpen W) (he0W : Cn.e 0 ∈ W) (hOo : IsOpen O)
    (hφ : DifferentiableOn ℂ φ O) (hψ : DifferentiableOn ℂ ψ W)
    (himg : φ '' O = X ∩ W) (hleft : ∀ u ∈ O, ψ (φ u) = u) :
    ∃ u₀ ∈ O, φ u₀ = Cn.e 0 ∧ ∃ i₀ : Fin d, fderiv ℂ (fun u => (φ u) 0) u₀ (Cn.e i₀) ≠ 0 := by
  have he0_im : Cn.e 0 ∈ φ '' O := himg.symm ▸ ⟨he0X, he0W⟩
  obtain ⟨u₀, hu₀O, hu₀_eq⟩ := he0_im
  refine ⟨u₀, hu₀O, hu₀_eq, ?_⟩
  have hφ_at : DifferentiableAt ℂ φ u₀ := hφ.differentiableAt (hOo.mem_nhds hu₀O)
  have hψ_at : DifferentiableAt ℂ ψ (Cn.e 0) := hψ.differentiableAt (hWo.mem_nhds he0W)
  let γ : ℂ → Cn d := fun c => ψ (c • Cn.e 0)
  have hγ_at : DifferentiableAt ℂ γ 1 := by
    have hsm : Differentiable ℂ (fun c : ℂ => c • (Cn.e 0 : Cn (m + 1))) :=
      differentiable_id.smul_const (Cn.e 0)
    have hψ' : DifferentiableAt ℂ ψ ((1 : ℂ) • (Cn.e 0 : Cn (m + 1))) := by simpa using hψ_at
    exact hψ'.comp 1 hsm.differentiableAt
  have hγ_one : γ 1 = u₀ := by
    dsimp only [γ]
    rw [one_smul, ← hu₀_eq, hleft u₀ hu₀O]
  let g0 : Cn d → ℂ := fun u => (φ u) 0
  have hg0_at : DifferentiableAt ℂ g0 u₀ :=
    (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).differentiableAt.comp u₀ hφ_at
  have hcomp_ev : (g0 ∘ γ) =ᶠ[𝓝 (1 : ℂ)] id := by
    have hcont : Continuous (fun c : ℂ => c • (Cn.e 0 : Cn (m + 1))) :=
      continuous_id.smul continuous_const
    have hW_c : ∀ᶠ c : ℂ in 𝓝 (1 : ℂ), c • (Cn.e 0 : Cn (m + 1)) ∈ W := by
      have ht : Filter.Tendsto (fun c : ℂ => c • (Cn.e 0 : Cn (m + 1))) (𝓝 1) (𝓝 (Cn.e 0)) := by
        simpa using (hcont.continuousAt (x := (1 : ℂ))).tendsto
      exact ht (hWo.mem_nhds he0W)
    have hne_c : ∀ᶠ c : ℂ in 𝓝 (1 : ℂ), c ≠ 0 := continuousAt_id.eventually_ne one_ne_zero
    filter_upwards [hW_c, hne_c] with c hcW hc0
    have hcXW : c • (Cn.e 0 : Cn (m + 1)) ∈ X ∩ W := ⟨hcone c hc0 _ he0X, hcW⟩
    rw [← himg] at hcXW
    obtain ⟨u, huO, hu_eq⟩ := hcXW
    change (φ (ψ (c • (Cn.e 0 : Cn (m + 1))))) 0 = c
    rw [← hu_eq, hleft u huO, hu_eq]
    simp
  have hderiv_1 : deriv (g0 ∘ γ) 1 = 1 := by
    rw [hcomp_ev.deriv_eq]
    simp
  have hchain : deriv (g0 ∘ γ) 1 = fderiv ℂ g0 u₀ (deriv γ 1) := by
    have h1 : HasDerivAt γ (deriv γ 1) 1 := hγ_at.hasDerivAt
    have h2 : HasFDerivAt g0 (fderiv ℂ g0 u₀) (γ 1) := by rw [hγ_one]; exact hg0_at.hasFDerivAt
    exact (h2.comp_hasDerivAt 1 h1).deriv
  by_contra hall
  push Not at hall
  have hsum : deriv γ 1 = ∑ i : Fin d, (deriv γ 1) i • Cn.e i :=
    cn_eq_sum_smul_e (deriv γ 1)
  have h0 : fderiv ℂ g0 u₀ (deriv γ 1) = 0 := by
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hall i, smul_zero]
  rw [← hchain, hderiv_1] at h0
  exact one_ne_zero h0

private noncomputable def sliceL1 (s : ℕ) : Cn 1 →L[ℂ] Cn (s + 1) :=
  (combine1CLM s).comp ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).prod (0 : Cn 1 →L[ℂ] Cn s))

private theorem sliceL1_apply (s : ℕ) (h : Cn 1) :
    sliceL1 s h = (h 0) • (Cn.e 0 : Cn (s + 1)) := by
  change combine1 (h 0) 0 = _
  exact combine1_smul_e0 (h 0)

private theorem combine1Param_apply {s : ℕ} (t : Cn 1) (v : Cn s) :
    combine1Param s (t, v) = combine1 (t 0) v := by
  apply Cn.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [combine1Param, combine1CLM, combine1]

private theorem combine1Param_eq_add {s : ℕ} (t : Cn 1) (v : Cn s) :
    combine1Param s (t, v) = combine1 0 v + sliceL1 s t := by
  apply Cn.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k <;> simp [combine1Param, sliceL1, combine1CLM, combine1]

private theorem slice_implicit_sol {m s : ℕ}
    {O : Set (Cn (s + 1))} {φ : Cn (s + 1) → Cn (m + 1)}
    (hOo : IsOpen O) (hφ : DifferentiableOn ℂ φ O)
    {u₀ : Cn (s + 1)} (hu₀O : u₀ ∈ O) (hu₀_eq : φ u₀ = Cn.e 0)
    (P : Cn (s + 1) ≃L[ℂ] Cn (s + 1)) (i₀ : Fin (s + 1))
    (hP_e0 : P (Cn.e 0) = Cn.e i₀) (hi₀ : fderiv ℂ (fun u => (φ u) 0) u₀ (Cn.e i₀) ≠ 0)
    (t₀ : Cn 1) (v₀ : Cn s)
    (ht₀_eq : t₀ = projFirst 1 (P.symm u₀)) (hv₀_eq : v₀ = projRest 1 (P.symm u₀)) :
    ∃ (ε σ_r : ℝ) (t_star : Cn s → Cn 1),
      0 < ε ∧ 0 < σ_r ∧
      (∀ v ∈ Metric.ball v₀ σ_r, P (combine1 ((t_star v) 0) v) ∈ O) ∧
      DifferentiableOn ℂ t_star (Metric.ball v₀ σ_r) ∧
      Set.MapsTo t_star (Metric.ball v₀ σ_r) (Metric.ball t₀ ε) ∧
      (∀ v ∈ Metric.ball v₀ σ_r, ∀ t ∈ Metric.ball t₀ ε,
        (φ (P (combine1 (t 0) v))) 0 = 1 ↔ t = t_star v) := by
  have hφ_at : DifferentiableAt ℂ φ u₀ := hφ.differentiableAt (hOo.mem_nhds hu₀O)
  have hu'₀_eq : combine1 (t₀ 0) v₀ = P.symm u₀ := by
    rw [ht₀_eq, hv₀_eq]
    apply Cn.ext
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · change (projFirst 1 (P.symm u₀)) 0 = (P.symm u₀) 0
      simp [projFirst]
    · have hj : (⟨1 + j.val, by omega⟩ : Fin (s + 1)) = j.succ := Fin.ext (by simp [Nat.add_comm])
      change (P.symm u₀) ⟨1 + j.val, by omega⟩ = (P.symm u₀) j.succ
      rw [hj]
  have hP_tv0 : P (combine1Param s (t₀, v₀)) = u₀ := by
    rw [combine1Param_apply, hu'₀_eq, P.apply_symm_apply]
  let Ω : Set (Cn 1 × Cn s) := {p | P (combine1Param s p) ∈ O}
  have hΩo : IsOpen Ω := hOo.preimage (P.continuous.comp (combine1Param s).continuous)
  have hmemΩ : (t₀, v₀) ∈ Ω := by
    change P (combine1Param s (t₀, v₀)) ∈ O
    rw [hP_tv0]
    exact hu₀O
  let c_one : Cn 1 := Cn.mk (fun _ => 1)
  let F : Cn 1 × Cn s → Cn 1 := fun p => projFirst 1 (φ (P (combine1Param s p))) - c_one
  have hF_diff : DifferentiableOn ℂ F Ω := by
    have harg : Differentiable ℂ (fun p : Cn 1 × Cn s => P (combine1Param s p)) :=
      (P.toContinuousLinearMap.comp (combine1Param s)).differentiable
    exact ((projFirst 1).differentiable.comp_differentiableOn
      (hφ.comp harg.differentiableOn fun _ hp => hp)).sub (differentiableOn_const c_one)
  have hF0 : F (t₀, v₀) = 0 := by
    dsimp only [F]
    rw [hP_tv0, hu₀_eq]
    apply Cn.ext; intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; simp [c_one, projFirst]
  let L : Cn 1 →L[ℂ] Cn 1 :=
    (projFirst 1).comp ((fderiv ℂ φ u₀).comp (P.toContinuousLinearMap.comp (sliceL1 s)))
  have hF_deriv : fderiv ℂ (fun t : Cn 1 => F (t, v₀)) t₀ = L := by
    have harg_deriv : HasFDerivAt (fun t : Cn 1 => P (combine1Param s (t, v₀)))
        (P.toContinuousLinearMap.comp (sliceL1 s)) t₀ := by
      have heq : (fun t : Cn 1 => P (combine1Param s (t, v₀))) =
          fun t : Cn 1 => P (combine1 0 v₀) + P (sliceL1 s t) := funext fun t => by
        rw [combine1Param_eq_add, P.map_add]
      rw [heq]
      exact (P.toContinuousLinearMap.comp (sliceL1 s)).hasFDerivAt.const_add _
    have hφ_at' : HasFDerivAt φ (fderiv ℂ φ u₀) (P (combine1Param s (t₀, v₀))) := by
      rw [hP_tv0]
      exact hφ_at.hasFDerivAt
    have hF_has : HasFDerivAt (fun t : Cn 1 => F (t, v₀)) L t₀ :=
      ((projFirst 1).hasFDerivAt.comp t₀ (hφ_at'.comp t₀ harg_deriv)).sub_const c_one
    exact hF_has.fderiv
  have hc₀_eq : ∀ h : Cn 1, L h =
      (h 0 * fderiv ℂ (fun u => (φ u) 0) u₀ (Cn.e i₀)) • (Cn.e 0 : Cn 1) := by
    intro h
    have hf0 : fderiv ℂ (fun u => (φ u) 0) u₀ =
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).comp (fderiv ℂ φ u₀) :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).hasFDerivAt.comp u₀
        hφ_at.hasFDerivAt).fderiv
    apply Cn.ext; intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    change (projFirst 1 ((fderiv ℂ φ u₀) (P (sliceL1 s h)))) 0 = _
    rw [sliceL1_apply, map_smul, map_smul, hP_e0, hf0]
    simp [projFirst]
  have hL_bij : Function.Bijective L := by
    let c₀ : ℂ := fderiv ℂ (fun u => (φ u) 0) u₀ (Cn.e i₀)
    constructor
    · intro h₁ h₂ heq
      have h0 := congrArg (fun x : Cn 1 => x 0) heq
      rw [hc₀_eq h₁, hc₀_eq h₂] at h0
      simp only [PiLp.smul_apply, smul_eq_mul, Cn.e_apply, ↓reduceIte, mul_one] at h0
      have hh0 : h₁ 0 = h₂ 0 := mul_right_cancel₀ hi₀ h0
      apply Cn.ext; intro k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk; exact hh0
    · intro y
      refine ⟨(y 0 / c₀) • (Cn.e 0 : Cn 1), ?_⟩
      rw [hc₀_eq]
      apply Cn.ext; intro k
      have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      simp only [PiLp.smul_apply, smul_eq_mul, Cn.e_apply, ↓reduceIte, mul_one]
      exact div_mul_cancel₀ _ hi₀
  have hBij : Function.Bijective (fderiv ℂ (fun t : Cn 1 => F (t, v₀)) t₀) := by
    rwa [hF_deriv]
  obtain ⟨ε, σ_r, t_star, hε, hσ_r, hsubΩ, ht_diff, _, ht_maps, _, ht_iff, _⟩ :=
    holomorphic_implicit_function_cn hΩo hmemΩ hF_diff hF0 hBij
  have hsub_O : ∀ v ∈ Metric.ball v₀ σ_r, P (combine1 ((t_star v) 0) v) ∈ O := fun v hv => by
    have hp : P (combine1Param s (t_star v, v)) ∈ O := hsubΩ ⟨ht_maps hv, hv⟩
    rwa [combine1Param_apply] at hp
  have hF_zero : ∀ v t, F (t, v) = 0 ↔ (φ (P (combine1 (t 0) v))) 0 = 1 := fun v t => by
    have hF_eq : F (t, v) = projFirst 1 (φ (P (combine1 (t 0) v))) - c_one := by
      dsimp only [F]
      rw [combine1Param_apply]
    rw [hF_eq]
    constructor
    · intro hFv
      have h0 := congrArg (fun x : Cn 1 => x 0) hFv
      change (projFirst 1 (φ (P (combine1 (t 0) v)))) 0 - c_one 0 = 0 at h0
      rw [sub_eq_zero] at h0
      simpa [projFirst, c_one] using h0
    · intro h1
      apply Cn.ext; intro i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      change (projFirst 1 (φ (P (combine1 (t 0) v)))) 0 - c_one 0 = 0
      simp [projFirst, c_one, h1]
  have h_iff_O : ∀ v ∈ Metric.ball v₀ σ_r, ∀ t ∈ Metric.ball t₀ ε,
      (φ (P (combine1 (t 0) v))) 0 = 1 ↔ t = t_star v := fun v hv t ht => by
    rw [← hF_zero v t]
    exact ht_iff v hv t ht
  exact ⟨ε, σ_r, t_star, hε, hσ_r, hsub_O, ht_diff, ht_maps, h_iff_O⟩

private theorem slice_chart_of_equiv {m s : ℕ} {X : Set (Cn (m + 1))}
    {W : Set (Cn (m + 1))} {O : Set (Cn (s + 1))} {φ : Cn (s + 1) → Cn (m + 1)}
    {ψ : Cn (m + 1) → Cn (s + 1)}
    (he0X : Cn.e 0 ∈ X) (hWo : IsOpen W) (he0W : Cn.e 0 ∈ W) (hOo : IsOpen O)
    (hφ : DifferentiableOn ℂ φ O) (hψ : DifferentiableOn ℂ ψ W)
    (himg : φ '' O = X ∩ W) (hleft : ∀ u ∈ O, ψ (φ u) = u)
    {u₀ : Cn (s + 1)} (hu₀O : u₀ ∈ O) (hu₀_eq : φ u₀ = Cn.e 0)
    (P : Cn (s + 1) ≃L[ℂ] Cn (s + 1)) (i₀ : Fin (s + 1))
    (hP_e0 : P (Cn.e 0) = Cn.e i₀) (hi₀ : fderiv ℂ (fun u => (φ u) 0) u₀ (Cn.e i₀) ≠ 0) :
    IsComplexManifoldAt s {y : Cn m | combine1 1 y ∈ X} (0 : Cn m) := by
  let Slice : Set (Cn m) := {y : Cn m | combine1 1 y ∈ X}
  have h0S : (0 : Cn m) ∈ Slice := by
    change combine1 1 (0 : Cn m) ∈ X
    rwa [combine1_one_zero]
  let u'₀ : Cn (s + 1) := P.symm u₀
  let t₀ : Cn 1 := projFirst 1 u'₀
  let v₀ : Cn s := projRest 1 u'₀
  obtain ⟨ε, σ_r, t_star, hε, hσ_r, hu_in_O, ht_diff, ht_maps, ht_iff⟩ :=
    slice_implicit_sol hOo hφ hu₀O hu₀_eq P i₀ hP_e0 hi₀ t₀ v₀ rfl rfl
  let u_fn : Cn s → Cn (s + 1) := fun v => P (combine1 ((t_star v) 0) v)
  have hu_diff : DifferentiableOn ℂ u_fn (Metric.ball v₀ σ_r) := by
    have ht0 : DifferentiableOn ℂ (fun v : Cn s => (t_star v) 0) (Metric.ball v₀ σ_r) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1)).differentiable.comp_differentiableOn ht_diff
    have hpair : DifferentiableOn ℂ (fun v : Cn s => ((t_star v) 0, v)) (Metric.ball v₀ σ_r) :=
      ht0.prodMk differentiableOn_id
    exact P.differentiable.comp_differentiableOn
      ((combine1CLM s).differentiable.comp_differentiableOn hpair)
  have hφu_coord0 : ∀ v ∈ Metric.ball v₀ σ_r, (φ (u_fn v)) 0 = 1 := fun v hv =>
    (ht_iff v hv (t_star v) (ht_maps hv)).mpr rfl
  let φ_s : Cn s → Cn m := fun v => projRest 1 (φ (u_fn v))
  let ψ_s : Cn m → Cn s := fun y => projRest 1 (P.symm (ψ (combine1 1 y)))
  let W_s : Set (Cn m) :=
    {y : Cn m | combine1 1 y ∈ W ∧
      projFirst 1 (P.symm (ψ (combine1 1 y))) ∈ Metric.ball t₀ ε ∧
      projRest 1 (P.symm (ψ (combine1 1 y))) ∈ Metric.ball v₀ σ_r}
  let O_s : Set (Cn s) := {v ∈ Metric.ball v₀ σ_r | φ_s v ∈ W_s}
  have hcomb1_cont : Continuous (fun y : Cn m => combine1 (1 : ℂ) y) :=
    (combine1CLM m).continuous.comp (continuous_const.prodMk continuous_id)
  have hW_so : IsOpen W_s := by
    let W_z : Set (Cn (m + 1)) :=
      W ∩ (((fun z => projFirst 1 (P.symm (ψ z))) ⁻¹' Metric.ball t₀ ε) ∩
        ((fun z => projRest 1 (P.symm (ψ z))) ⁻¹' Metric.ball v₀ σ_r))
    have hW_zo : IsOpen W_z := by
      have hcont1 : ContinuousOn (fun z => projFirst 1 (P.symm (ψ z))) W :=
        (projFirst 1).continuous.comp_continuousOn
          (P.symm.continuous.comp_continuousOn hψ.continuousOn)
      have hcont2 : ContinuousOn (fun z => projRest 1 (P.symm (ψ z))) W :=
        (projRest 1).continuous.comp_continuousOn
          (P.symm.continuous.comp_continuousOn hψ.continuousOn)
      have h1 : IsOpen (W ∩ (fun z => projFirst 1 (P.symm (ψ z))) ⁻¹' Metric.ball t₀ ε) :=
        hcont1.isOpen_inter_preimage hWo Metric.isOpen_ball
      have hcont2' : ContinuousOn (fun z => projRest 1 (P.symm (ψ z)))
          (W ∩ (fun z => projFirst 1 (P.symm (ψ z))) ⁻¹' Metric.ball t₀ ε) :=
        hcont2.mono Set.inter_subset_left
      have h2 := hcont2'.isOpen_inter_preimage h1 (Metric.isOpen_ball (x := v₀) (ε := σ_r))
      have heq : W_z = (W ∩ (fun z => projFirst 1 (P.symm (ψ z))) ⁻¹' Metric.ball t₀ ε) ∩
          ((fun z => projRest 1 (P.symm (ψ z))) ⁻¹' Metric.ball v₀ σ_r) := by
        ext z; simp [W_z, and_assoc]
      rw [heq]
      exact h2
    have hW_s_eq : W_s = (fun y : Cn m => combine1 (1 : ℂ) y) ⁻¹' W_z := by
      ext y; simp [W_s, W_z]
    rw [hW_s_eq]
    exact hW_zo.preimage hcomb1_cont
  have h0W_s : (0 : Cn m) ∈ W_s := by
    refine ⟨?_, ?_, ?_⟩
    · rw [combine1_one_zero]
      exact he0W
    · rw [combine1_one_zero, ← hu₀_eq, hleft u₀ hu₀O]
      exact Metric.mem_ball_self hε
    · rw [combine1_one_zero, ← hu₀_eq, hleft u₀ hu₀O]
      exact Metric.mem_ball_self hσ_r
  have hφ_s_diff : DifferentiableOn ℂ φ_s (Metric.ball v₀ σ_r) :=
    (projRest 1).differentiable.comp_differentiableOn
      (hφ.comp hu_diff hu_in_O)
  have hO_so : IsOpen O_s :=
    hφ_s_diff.continuousOn.isOpen_inter_preimage Metric.isOpen_ball hW_so
  have hψ_s_diff : DifferentiableOn ℂ ψ_s W_s := by
    have hcomb_diff : Differentiable ℂ (fun y : Cn m => combine1 (1 : ℂ) y) :=
      (combine1CLM m).differentiable.comp ((differentiable_const 1).prodMk differentiable_id)
    exact ((projRest 1).differentiable.comp P.symm.differentiable).comp_differentiableOn
      (hψ.comp hcomb_diff.differentiableOn fun _ hy => hy.1)
  have himg_s : φ_s '' O_s = Slice ∩ W_s := by
    ext y
    constructor
    · rintro ⟨v, hvO_s, rfl⟩
      refine ⟨?_, hvO_s.2⟩
      change combine1 1 (projRest 1 (φ (u_fn v))) ∈ X
      rw [combine1_projRest_of_zero_eq_one (hφu_coord0 v hvO_s.1)]
      exact (himg.subset ⟨u_fn v, hu_in_O v hvO_s.1, rfl⟩).1
    · rintro ⟨hyS, hyW_s⟩
      have hyXW : combine1 1 y ∈ X ∩ W := ⟨hyS, hyW_s.1⟩
      rw [← himg] at hyXW
      obtain ⟨u, huO, hu_eq⟩ := hyXW
      let u' := P.symm u
      let t : Cn 1 := projFirst 1 u'
      let v : Cn s := projRest 1 u'
      have hu'_eq : combine1 (t 0) v = u' := by
        apply Cn.ext
        intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · change t 0 = u' 0
          simp [t, projFirst]
        · have hj : (⟨1 + j.val, by omega⟩ : Fin (s + 1)) = j.succ := Fin.ext (by simp [Nat.add_comm])
          change u' ⟨1 + j.val, by omega⟩ = u' j.succ
          rw [hj]
      have hψ_u : ψ (combine1 1 y) = u := by rw [← hu_eq, hleft u huO]
      have ht_ball : t ∈ Metric.ball t₀ ε := by
        have h1 : projFirst 1 (P.symm (ψ (combine1 1 y))) ∈ Metric.ball t₀ ε := hyW_s.2.1
        rwa [hψ_u] at h1
      have hv_ball : v ∈ Metric.ball v₀ σ_r := by
        have h2 : projRest 1 (P.symm (ψ (combine1 1 y))) ∈ Metric.ball v₀ σ_r := hyW_s.2.2
        rwa [hψ_u] at h2
      have hcoord : (φ (P (combine1 (t 0) v))) 0 = 1 := by
        rw [hu'_eq, P.apply_symm_apply u, hu_eq]
        rfl
      have ht_star : t = t_star v := (ht_iff v hv_ball t ht_ball).mp hcoord
      have hu_fn_v : u_fn v = u := by
        dsimp only [u_fn]
        rw [← ht_star, hu'_eq, P.apply_symm_apply]
      have hφ_s_eq : φ_s v = y := by
        dsimp only [φ_s]
        rw [hu_fn_v, hu_eq, projRest_one_combine1]
      refine ⟨v, ⟨hv_ball, ?_⟩, hφ_s_eq⟩
      rwa [hφ_s_eq]
  have hleft_s : ∀ v ∈ O_s, ψ_s (φ_s v) = v := by
    intro v hv
    dsimp only [ψ_s, φ_s]
    rw [combine1_projRest_of_zero_eq_one (hφu_coord0 v hv.1), hleft (u_fn v) (hu_in_O v hv.1)]
    dsimp only [u_fn]
    rw [P.symm_apply_apply, projRest_one_combine1]
  exact ⟨h0S, W_s, O_s, φ_s, ψ_s, hW_so, h0W_s, hO_so,
    hφ_s_diff.mono (fun _ hv => hv.1), hψ_s_diff, himg_s, hleft_s⟩

theorem slice_isComplexManifoldAt_of_cone {m d : ℕ} (hd : 1 ≤ d) {X : Set (Cn (m + 1))}
    (hcone : ∀ c : ℂ, c ≠ 0 → ∀ z ∈ X, c • z ∈ X)
    (hman : IsComplexManifoldAt d X (Cn.e 0)) :
    IsComplexManifoldAt (d - 1) {y : Cn m | combine1 1 y ∈ X} (0 : Cn m) := by
  obtain ⟨s, rfl⟩ : ∃ s, d = s + 1 := ⟨d - 1, by omega⟩
  change IsComplexManifoldAt s {y : Cn m | combine1 1 y ∈ X} (0 : Cn m)
  obtain ⟨he0X, W, O, φ, ψ, hWo, he0W, hOo, hφ, hψ, himg, hleft⟩ := hman
  obtain ⟨u₀, hu₀O, hu₀_eq, i₀, hi₀⟩ :=
    slice_partial_deriv_ne_zero hcone he0X hWo he0W hOo hφ hψ himg hleft
  exact slice_chart_of_equiv he0X hWo he0W hOo hφ hψ himg hleft hu₀O hu₀_eq
    (swapCoord0 i₀) i₀ (swapCoord0_apply_e0 i₀) hi₀

theorem exists_cle_slice_inter_coord_eq_zero {m d : ℕ} (hd : 1 ≤ d) (hd1 : d - 1 ≤ m)
    {Slice : Set (Cn m)} (hman : IsComplexManifoldAt (d - 1) Slice (0 : Cn m)) :
    ∃ (B : Cn m ≃L[ℂ] Cn m) (W_s : Set (Cn m)),
      IsOpen W_s ∧ (0 : Cn m) ∈ W_s ∧
      ∀ y ∈ (B '' Slice) ∩ W_s, (∀ i : Fin (d - 1), y ⟨i.val, by omega⟩ = 0) → y = 0 := by
  classical
  let _ := hd
  by_cases hk0 : d - 1 = 0
  · have hman0 : IsComplexManifoldAt 0 Slice (0 : Cn m) := hk0 ▸ hman
    obtain ⟨h0S, W, O, φ, _, hWo, h0W, _, _, _, himg, _⟩ := hman0
    refine ⟨ContinuousLinearEquiv.refl ℂ (Cn m), W, hWo, h0W, fun y hy _ => ?_⟩
    have hySW : y ∈ Slice ∩ W := ⟨by simpa using hy.1, hy.2⟩
    rw [← himg] at hySW
    obtain ⟨u, _, rfl⟩ := hySW
    have h0SW : (0 : Cn m) ∈ Slice ∩ W := ⟨h0S, h0W⟩
    rw [← himg] at h0SW
    obtain ⟨u₀, _, hu₀⟩ := h0SW
    rw [Subsingleton.elim u u₀, hu₀]
  · obtain ⟨k', rfl⟩ : ∃ k', d = k' + 2 := ⟨d - 2, by omega⟩
    let k : ℕ := k' + 1
    change IsComplexManifoldAt k Slice (0 : Cn m) at hman
    have hk_le : k ≤ m := hd1
    obtain ⟨h0S, W, O, φ, ψ, hWo, h0W, hOo, hφ, hψ, himg, hleft⟩ := hman
    have h0_im : (0 : Cn m) ∈ φ '' O := himg.symm ▸ ⟨h0S, h0W⟩
    obtain ⟨u₀, hu₀O, hu₀_eq⟩ := h0_im
    have hφ_at : DifferentiableAt ℂ φ u₀ := hφ.differentiableAt (hOo.mem_nhds hu₀O)
    have hψ_at : DifferentiableAt ℂ ψ 0 := hψ.differentiableAt (hWo.mem_nhds h0W)
    have hcomp_eq : (ψ ∘ φ) =ᶠ[𝓝 u₀] id :=
      Filter.eventually_of_mem (hOo.mem_nhds hu₀O) fun u hu => hleft u hu
    have hfderiv_comp : (fderiv ℂ ψ 0).comp (fderiv ℂ φ u₀) = ContinuousLinearMap.id ℂ (Cn k) := by
      have h1 : HasFDerivAt (ψ ∘ φ) ((fderiv ℂ ψ 0).comp (fderiv ℂ φ u₀)) u₀ := by
        have hψ' : HasFDerivAt ψ (fderiv ℂ ψ 0) (φ u₀) := by rw [hu₀_eq]; exact hψ_at.hasFDerivAt
        exact hψ'.comp u₀ hφ_at.hasFDerivAt
      have h2 : HasFDerivAt (id : Cn k → Cn k) (ContinuousLinearMap.id ℂ (Cn k)) u₀ :=
        (ContinuousLinearMap.id ℂ (Cn k)).hasFDerivAt
      exact (hcomp_eq.hasFDerivAt_iff.mp h1).unique h2
    let T : Cn k →L[ℂ] Cn m := fderiv ℂ φ u₀
    have hinjT : Function.Injective T := fun u₁ u₂ hu => by
      have := congrArg (fderiv ℂ ψ 0) hu
      simpa [T, ← ContinuousLinearMap.comp_apply, hfderiv_comp] using this
    let eval_j : Fin m → Module.Dual ℂ (Cn k) := fun j =>
      (EuclideanSpace.proj (𝕜 := ℂ) j).toLinearMap.comp T.toLinearMap
    have hspan : ⊤ ≤ Submodule.span ℂ (Set.range eval_j) := by
      rw [top_le_iff]
      by_contra hne
      let S_span := Submodule.span ℂ (Set.range eval_j)
      have hfin_lt : Module.finrank ℂ S_span < Module.finrank ℂ (Module.Dual ℂ (Cn k)) :=
        Submodule.finrank_lt hne
      let ev : Cn k →ₗ[ℂ] Module.Dual ℂ S_span :=
        { toFun := fun u =>
            { toFun := fun ℓ => ℓ.1 u
              map_add' := fun _ _ => by simp
              map_smul' := fun _ _ => by simp }
          map_add' := fun _ _ => by ext _; simp
          map_smul' := fun _ _ => by ext _; simp }
      have hev_inj : ¬ Function.Injective ev := fun hinj => by
        have hle := LinearMap.finrank_le_finrank_of_injective hinj
        rw [Subspace.dual_finrank_eq] at hle
        have hfin_k : Module.finrank ℂ (Cn k) = k := by simp [Cn]
        have hfin_d : Module.finrank ℂ (Module.Dual ℂ (Cn k)) = k := by
          rw [Subspace.dual_finrank_eq, hfin_k]
        omega
      rw [Function.Injective] at hev_inj
      push Not at hev_inj
      obtain ⟨u₁, u₂, hev_eq, hu_ne⟩ := hev_inj
      let u := u₁ - u₂
      have hu0 : u ≠ 0 := sub_ne_zero.mpr hu_ne
      have hTu : T u = 0 := by
        apply Cn.ext; intro j
        have hj1 := congrArg (fun φ_d : Module.Dual ℂ S_span =>
          φ_d ⟨eval_j j, Submodule.subset_span ⟨j, rfl⟩⟩) hev_eq
        change eval_j j u₁ = eval_j j u₂ at hj1
        change (T (u₁ - u₂)) j = 0
        rw [map_sub, PiLp.sub_apply, sub_eq_zero]
        exact hj1
      exact hu0 (hinjT (hTu.trans (map_zero T).symm))
    let b := Module.Basis.ofSpan hspan
    have hb_sub := Module.Basis.ofSpan_subset hspan
    have hmem_f : ∀ x, ∃ j : Fin m, eval_j j = b x := fun x => by
      obtain ⟨j, hj⟩ := hb_sub ⟨x, rfl⟩
      exact ⟨j, hj⟩
    choose f hf_eq using hmem_f
    have hf_inj : Function.Injective f := fun x₁ x₂ h => by
      apply b.injective
      rw [← hf_eq x₁, ← hf_eq x₂, h]
    have hk_dual : Module.finrank ℂ (Module.Dual ℂ (Cn k)) = k := by
      rw [Subspace.dual_finrank_eq]; simp [Cn]
    obtain ⟨eIdx⟩ := exists_equiv_fin_of_basis b (Finite.of_injective f hf_inj) hk_dual
    let ι : Fin k ↪ Fin m := ⟨fun i => f (eIdx i), fun i₁ i₂ h => eIdx.injective (hf_inj h)⟩
    let b' := b.reindex eIdx.symm
    have hb'_eq : ∀ i : Fin k, b' i = eval_j (ι i) := fun i => by
      change (b.reindex eIdx.symm) i = eval_j (f (eIdx i))
      rw [Module.Basis.coe_reindex, Equiv.symm_symm, Function.comp_apply, hf_eq]
    let S₁ : Finset (Fin m) :=
      Finset.univ.map ⟨fun i : Fin k => ⟨i.val, lt_of_lt_of_le i.isLt hk_le⟩,
        fun a b h => Fin.ext (Fin.mk.inj h)⟩
    let S₂ : Finset (Fin m) := Finset.univ.map ι
    have hS₁_card : S₁.card = k := by simp [S₁]
    have hS₂_card : S₂.card = k := by simp [S₂]
    have hcompl_card : Fintype.card {j : Fin m // j ∉ S₁} = Fintype.card {j : Fin m // j ∉ S₂} := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe S₁,
        Fintype.card_coe S₂, hS₁_card, hS₂_card]
    let e_compl : {j : Fin m // j ∉ S₁} ≃ {j : Fin m // j ∉ S₂} :=
      Fintype.equivOfCardEq hcompl_card
    let σ_fun : Fin m → Fin m := fun j =>
      if hj : j.val < k then ι ⟨j.val, hj⟩
      else (e_compl ⟨j, by
        simp only [S₁, Finset.mem_map, Finset.mem_univ, true_and, not_exists]
        intro i hi
        have hlt : j.val < k := by
          have hve := congrArg (Fin.val : Fin m → ℕ) hi
          rw [← hve]
          exact i.isLt
        exact hj hlt⟩).1
    have hσ_inj : Function.Injective σ_fun := by
      have hnot : ∀ x : {j : Fin m // j ∉ S₁}, (e_compl x).1 ∉ S₂ := fun x => (e_compl x).2
      intro j₁ j₂ heq
      change (if hj : j₁.val < k then ι ⟨j₁.val, hj⟩ else (e_compl _).1) =
        (if hj : j₂.val < k then ι ⟨j₂.val, hj⟩ else (e_compl _).1) at heq
      split_ifs at heq with h1 h2 h2
      · have hι : (⟨j₁.val, h1⟩ : Fin k) = ⟨j₂.val, h2⟩ := ι.injective heq
        exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) hι)
      · have hmem : ι ⟨j₁.val, h1⟩ ∈ S₂ := by
          simp only [S₂, Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨⟨j₁.val, h1⟩, rfl⟩
        exact False.elim (hnot _ (heq ▸ hmem))
      · have hmem : ι ⟨j₂.val, h2⟩ ∈ S₂ := by
          simp only [S₂, Finset.mem_map, Finset.mem_univ, true_and]
          exact ⟨⟨j₂.val, h2⟩, rfl⟩
        exact False.elim (hnot _ (heq.symm ▸ hmem))
      · have hval : (⟨j₁, _⟩ : {j : Fin m // j ∉ S₁}) = ⟨j₂, _⟩ :=
          e_compl.injective (Subtype.ext heq)
        exact congrArg Subtype.val hval
    let σ : Equiv.Perm (Fin m) := Equiv.ofBijective σ_fun (Finite.injective_iff_bijective.mp hσ_inj)
    let B_lin : Cn m →ₗ[ℂ] Cn m :=
      { toFun := fun y => Cn.mk fun j => y (σ j)
        map_add' := fun _ _ => Cn.ext fun _ => rfl
        map_smul' := fun _ _ => Cn.ext fun _ => rfl }
    let B_inv : Cn m →ₗ[ℂ] Cn m :=
      { toFun := fun y => Cn.mk fun j => y (σ.symm j)
        map_add' := fun _ _ => Cn.ext fun _ => rfl
        map_smul' := fun _ _ => Cn.ext fun _ => rfl }
    have hB_left : B_inv.comp B_lin = LinearMap.id := by
      ext y j; change y (σ (σ.symm j)) = y j; simp
    have hB_right : B_lin.comp B_inv = LinearMap.id := by
      ext y j; change y (σ.symm (σ j)) = y j; simp
    let B : Cn m ≃L[ℂ] Cn m :=
      (LinearEquiv.ofLinearMap B_lin B_inv hB_right hB_left).toContinuousLinearEquiv
    have hproj_B : ∀ y : Cn m, projFirst k (B y) = Cn.mk fun i : Fin k => y (ι i) := fun y => by
      apply Cn.ext; intro i
      have hi : i.val < m := lt_of_lt_of_le i.isLt hk_le
      change (if h : i.val < m then (B y) ⟨i.val, h⟩ else 0) = y (ι i)
      simp only [hi, ↓reduceDIte]
      change y (σ ⟨i.val, hi⟩) = y (ι i)
      have hσi : σ ⟨i.val, hi⟩ = ι i := by
        change σ_fun ⟨i.val, hi⟩ = ι i
        simp [σ_fun, i.isLt]
      rw [hσi]
    let proj_ι : Cn m →L[ℂ] Cn k := (projFirst k).comp B.toContinuousLinearMap
    have hinj_comp : Function.Injective (proj_ι.comp T) := by
      intro u₁ u₂ hu
      rw [← sub_eq_zero]
      by_contra hu0
      let u := u₁ - u₂
      have hproj_u : proj_ι (T u) = 0 := by
        change proj_ι (T (u₁ - u₂)) = 0
        rw [map_sub, map_sub, sub_eq_zero]
        exact hu
      have hb'_u : ∀ i : Fin k, b' i u = 0 := fun i => by
        rw [hb'_eq i]
        have hi := congrArg (fun v : Cn k => v i) hproj_u
        change (projFirst k (B (T u))) i = 0 at hi
        rw [hproj_B] at hi
        exact hi
      have hdual_u : ∀ ℓ : Module.Dual ℂ (Cn k), ℓ u = 0 := fun ℓ => by
        rw [← b'.sum_repr ℓ]
        simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun i _ => by rw [hb'_u i, mul_zero]
      apply hu0
      apply Cn.ext; intro i
      exact hdual_u (EuclideanSpace.proj (𝕜 := ℂ) i).toLinearMap
    have hbij : Function.Bijective (proj_ι.comp T) :=
      ⟨hinj_comp, (LinearMap.injective_iff_surjective (f := (proj_ι.comp T).toLinearMap)).mp hinj_comp⟩
    let F : Cn k × Cn k → Cn k := fun p => proj_ι (φ p.1) - p.2
    let Ω : Set (Cn k × Cn k) := O ×ˢ Set.univ
    have hΩo : IsOpen Ω := hOo.prod isOpen_univ
    have hmemΩ : (u₀, (0 : Cn k)) ∈ Ω := ⟨hu₀O, Set.mem_univ _⟩
    have hF_diff : DifferentiableOn ℂ F Ω :=
      ((proj_ι.differentiable.comp_differentiableOn hφ).comp differentiableOn_fst
        (fun _ hp => hp.1)).sub differentiableOn_snd
    have hF0 : F (u₀, (0 : Cn k)) = 0 := by simp [F, hu₀_eq]
    have hF_fderiv : fderiv ℂ (fun u => F (u, (0 : Cn k))) u₀ = proj_ι.comp T := by
      have hasF : HasFDerivAt (fun u => F (u, (0 : Cn k))) (proj_ι.comp T) u₀ :=
        (proj_ι.hasFDerivAt.comp u₀ hφ_at.hasFDerivAt).sub_const (0 : Cn k)
      exact hasF.fderiv
    have hBij' : Function.Bijective (fderiv ℂ (fun u => F (u, (0 : Cn k))) u₀) := by
      rwa [hF_fderiv]
    obtain ⟨ε, σ_r, u_star, hε, hσ_r, _, _, _, _, hu_zero, hu_iff, _⟩ :=
      holomorphic_implicit_function_cn hΩo hmemΩ hF_diff hF0 hBij'
    let W_B : Set (Cn m) := B.symm ⁻¹' W
    have hW_Bo : IsOpen W_B := hWo.preimage B.symm.continuous
    have h0W_B : (0 : Cn m) ∈ W_B := by simpa [W_B] using h0W
    let W_s : Set (Cn m) :=
      W_B ∩ ((fun y => ψ (B.symm y)) ⁻¹' Metric.ball u₀ ε) ∩
        ((projFirst k : Cn m → Cn k) ⁻¹' Metric.ball (0 : Cn k) σ_r)
    have hW_so : IsOpen W_s := by
      have hψB_cont : ContinuousOn (fun y => ψ (B.symm y)) W_B :=
        hψ.continuousOn.comp B.symm.continuous.continuousOn fun _ hy => hy
      have h1 : IsOpen (W_B ∩ (fun y => ψ (B.symm y)) ⁻¹' Metric.ball u₀ ε) :=
        hψB_cont.isOpen_inter_preimage hW_Bo Metric.isOpen_ball
      exact h1.inter (Metric.isOpen_ball.preimage (projFirst k).continuous)
    have h0W_s : (0 : Cn m) ∈ W_s := by
      refine ⟨⟨h0W_B, ?_⟩, ?_⟩
      · change ψ (B.symm 0) ∈ Metric.ball u₀ ε
        rw [map_zero, ← hu₀_eq, hleft u₀ hu₀O]
        exact Metric.mem_ball_self hε
      · change projFirst k (0 : Cn m) ∈ Metric.ball (0 : Cn k) σ_r
        rw [map_zero]
        exact Metric.mem_ball_self hσ_r
    refine ⟨B, W_s, hW_so, h0W_s, fun y hy hzero => ?_⟩
    obtain ⟨⟨x, hxS, rfl⟩, hyW_s⟩ := hy
    have hxW : x ∈ Slice ∩ W := ⟨hxS, by simpa [W_B] using hyW_s.1.1⟩
    rw [← himg] at hxW
    obtain ⟨u, huO, hu_eq⟩ := hxW
    have hu_val : ψ (B.symm (B x)) = u := by rw [B.symm_apply_apply, ← hu_eq, hleft u huO]
    have hu_ball : u ∈ Metric.ball u₀ ε := by
      have hy_ball : ψ (B.symm (B x)) ∈ Metric.ball u₀ ε := hyW_s.1.2
      rwa [hu_val] at hy_ball
    have hproj_zero : projFirst k (B x) = 0 := by
      apply Cn.ext; intro i
      have hi : i.val < m := lt_of_lt_of_le i.isLt hk_le
      change (if h : i.val < m then (B x) ⟨i.val, h⟩ else 0) = 0
      simp only [hi, ↓reduceDIte]
      exact hzero ⟨i.val, by omega⟩
    have hFu0 : F (u, (0 : Cn k)) = 0 := by
      dsimp only [F]
      rw [hu_eq]
      change projFirst k (B x) - 0 = 0
      rw [hproj_zero, sub_zero]
    have hu_eq_u₀ : u = u₀ := by
      rw [← hu_zero]
      exact (hu_iff 0 (Metric.mem_ball_self hσ_r) u hu_ball).mp hFu0
    rw [← hu_eq, hu_eq_u₀, hu₀_eq, map_zero]

/-! ### 3. Strict blow-up component at `e₀` and purity assembly -/

private theorem isLocalBiholo_cle {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) :
    IsLocalBiholo n Set.univ Set.univ 0 0 (A : Cn n → Cn n) (A.symm : Cn n → Cn n) :=
  { isOpen_left := isOpen_univ
    isOpen_right := isOpen_univ
    mem_left := Set.mem_univ 0
    mem_right := Set.mem_univ 0
    holo_fwd := A.differentiable.differentiableOn
    holo_bwd := A.symm.differentiable.differentiableOn
    map_pt := map_zero A
    inv_pt := map_zero A.symm
    left_inv := Filter.Eventually.of_forall fun z => A.symm_apply_apply z
    right_inv := Filter.Eventually.of_forall fun z => A.apply_symm_apply z }

private theorem mapCLE_eq_comapGerm {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    SetGerm.mapCLE A V =
      comapGerm (A.symm : Cn n → Cn n) (isLocalBiholo_cle A).continuousAt_bwd
        (isLocalBiholo_cle A).inv_pt V := by
  induction V using Quotient.inductionOn' with
  | h X =>
    change SetGerm.ofSet (A '' X) = SetGerm.ofSet (A.symm ⁻¹' X)
    congr 1
    ext w
    exact ⟨fun ⟨x, hx, hAx⟩ => by rw [← hAx]; simpa using hx,
      fun hw => ⟨A.symm w, hw, A.apply_symm_apply w⟩⟩

private theorem isIrreducibleAnalyticGerm_mapCLE_iff {n : ℕ} (A : Cn n ≃L[ℂ] Cn n)
    (V : SetGerm0 n) :
    (SetGerm.mapCLE A V).IsIrreducibleAnalyticGerm ↔ V.IsIrreducibleAnalyticGerm := by
  rw [mapCLE_eq_comapGerm]
  exact isIrreducibleAnalyticGerm_comapGerm_iff (isLocalBiholo_cle A) V

private theorem dimWithBot_mapCLE {n : ℕ} (A : Cn n ≃L[ℂ] Cn n) (V : SetGerm0 n) :
    (SetGerm.mapCLE A V).dimWithBot = V.dimWithBot := by
  rw [mapCLE_eq_comapGerm]
  exact dimWithBot_comapGerm (isLocalBiholo_cle A) V

private theorem hasDimNear_dim_of_ne_bot {n : ℕ} {V : SetGerm0 n} (hne : V.dimWithBot ≠ ⊥) :
    V.HasDimNear V.dim := by
  let S : Set ℕ := {d : ℕ | V.HasDimNear d}
  have hS_ne : S.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have himg : ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ∅ := by
      rw [Set.image_eq_empty]; exact hEmp
    have hbot : V.dimWithBot = ⊥ := by
      unfold SetGerm.dimWithBot
      change sSup ((fun d : ℕ => (d : WithBot ℕ)) '' S) = ⊥
      rw [himg, csSup_empty]
    exact hne hbot
  have hS_bdd : BddAbove S := ⟨n, fun _ hd => hd.le_ambient⟩
  exact Nat.sSup_mem hS_ne hS_bdd

private theorem combine1_zero_zero {m : ℕ} : combine1 (0 : ℂ) (0 : Cn m) = 0 := by
  apply Cn.ext; intro k
  refine Fin.cases rfl (fun _ => rfl) k

private theorem projRest_e0 {m : ℕ} : projRest 1 (Cn.e 0 : Cn (m + 1)) = 0 := by
  apply Cn.ext; intro j
  change (Cn.e 0 : Cn (m + 1)) ⟨1 + j.val, by omega⟩ = 0
  rw [Cn.e_apply]
  have hne : (⟨1 + j.val, by omega⟩ : Fin (m + 1)) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    change 1 + j.val = 0 at hv
    omega
  simp [hne]

private theorem cle_map_eq_e0 {m : ℕ} {w : Cn (m + 1)} (hw : w ≠ 0) :
    ∃ A : Cn (m + 1) ≃L[ℂ] Cn (m + 1), A w = Cn.e 0 := by
  have hex : ∃ i₀ : Fin (m + 1), w i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw (Cn.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 i₀
  let S_lin : Cn (m + 1) →ₗ[ℂ] Cn (m + 1) :=
    { toFun := fun z => Cn.mk (fun k => z (σ k))
      map_add' := fun _ _ => Cn.ext fun _ => rfl
      map_smul' := fun _ _ => Cn.ext fun _ => rfl }
  have hS_inv : S_lin.comp S_lin = LinearMap.id := by
    ext z k
    change z (σ (σ k)) = z k
    simp [σ]
  let S : Cn (m + 1) ≃L[ℂ] Cn (m + 1) :=
    (LinearEquiv.ofLinearMap S_lin S_lin hS_inv hS_inv).toContinuousLinearEquiv
  let v : Cn (m + 1) := S w
  have hv0 : v 0 ≠ 0 := by
    change w (σ 0) ≠ 0
    simpa [σ] using hi₀
  let B_lin : Cn (m + 1) →ₗ[ℂ] Cn (m + 1) :=
    { toFun := fun z => Cn.mk (Fin.cases (z 0 / v 0) (fun j => z j.succ - (z 0 / v 0) * v j.succ))
      map_add' := fun x y => by
        apply Cn.ext; intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · change (x 0 + y 0) / v 0 = x 0 / v 0 + y 0 / v 0; ring
        · change (x j.succ + y j.succ) - ((x 0 + y 0) / v 0) * v j.succ =
            (x j.succ - (x 0 / v 0) * v j.succ) + (y j.succ - (y 0 / v 0) * v j.succ); ring
      map_smul' := fun c x => by
        apply Cn.ext; intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · change (c * x 0) / v 0 = c * (x 0 / v 0); ring
        · change (c * x j.succ) - ((c * x 0) / v 0) * v j.succ =
            c * (x j.succ - (x 0 / v 0) * v j.succ); ring }
  let B_inv : Cn (m + 1) →ₗ[ℂ] Cn (m + 1) :=
    { toFun := fun u => Cn.mk (Fin.cases (u 0 * v 0) (fun j => u 0 * v j.succ + u j.succ))
      map_add' := fun x y => by
        apply Cn.ext; intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · change (x 0 + y 0) * v 0 = x 0 * v 0 + y 0 * v 0; ring
        · change (x 0 + y 0) * v j.succ + (x j.succ + y j.succ) =
            (x 0 * v j.succ + x j.succ) + (y 0 * v j.succ + y j.succ); ring
      map_smul' := fun c x => by
        apply Cn.ext; intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · change (c * x 0) * v 0 = c * (x 0 * v 0); ring
        · change (c * x 0) * v j.succ + (c * x j.succ) =
            c * (x 0 * v j.succ + x j.succ); ring }
  have hB_left : B_lin.comp B_inv = LinearMap.id := by
    ext u k
    refine Fin.cases ?_ (fun j => ?_) k
    · change (u 0 * v 0) / v 0 = u 0
      exact mul_div_cancel_right₀ _ hv0
    · change (u 0 * v j.succ + u j.succ) - ((u 0 * v 0) / v 0) * v j.succ = u j.succ
      rw [mul_div_cancel_right₀ _ hv0]; ring
  have hB_right : B_inv.comp B_lin = LinearMap.id := by
    ext z k
    refine Fin.cases ?_ (fun j => ?_) k
    · change (z 0 / v 0) * v 0 = z 0
      exact div_mul_cancel₀ _ hv0
    · change (z 0 / v 0) * v j.succ + (z j.succ - (z 0 / v 0) * v j.succ) = z j.succ
      ring
  let B : Cn (m + 1) ≃L[ℂ] Cn (m + 1) :=
    (LinearEquiv.ofLinearMap B_lin B_inv hB_left hB_right).toContinuousLinearEquiv
  refine ⟨S.trans B, ?_⟩
  apply Cn.ext
  intro k
  change (B v) k = (Cn.e 0 : Cn (m + 1)) k
  refine Fin.cases ?_ (fun j => ?_) k
  · change v 0 / v 0 = (Cn.e 0 : Cn (m + 1)) 0
    rw [div_self hv0, Cn.e_apply]; simp
  · change v j.succ - (v 0 / v 0) * v j.succ = (Cn.e 0 : Cn (m + 1)) j.succ
    rw [div_self hv0, one_mul, sub_self, Cn.e_apply]; simp

private theorem combine1_projRest {m : ℕ} (z : Cn (m + 1)) :
    combine1 (z 0) (projRest 1 z) = z := by
  apply Cn.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · have hj : (⟨1 + j.val, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp [Nat.add_comm])
    change z ⟨1 + j.val, by omega⟩ = z j.succ
    rw [hj]

private theorem blowupMap_eq_sum (m : ℕ) (z : Cn (m + 1)) :
    blowupMap m z = z 0 • Cn.e 0 + ∑ j : Fin m, (z 0 * z j.succ) • Cn.e j.succ := by
  apply Cn.ext
  intro k
  change Fin.cases (z 0) (fun j => z 0 * z j.succ) k =
    (z 0 • (Cn.e 0 : Cn (m + 1)) +
      ∑ j : Fin m, (z 0 * z j.succ) • (Cn.e j.succ : Cn (m + 1))) k
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Cn.e_apply]
  have hsum : (∑ j : Fin m, (z 0 * z j.succ) • (Cn.e j.succ : Cn (m + 1))) k =
      ∑ j : Fin m, (z 0 * z j.succ) * if k = j.succ then (1 : ℂ) else 0 := by
    change (EuclideanSpace.proj (𝕜 := ℂ) k)
      (∑ j : Fin m, (z 0 * z j.succ) • (Cn.e j.succ : Cn (m + 1))) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    congr 1
    exact Cn.e_apply j.succ k
  rw [hsum]
  refine Fin.cases ?_ ?_ k
  · simp only [Fin.cases_zero, ↓reduceIte, mul_one]
    symm
    rw [add_eq_left]
    exact Finset.sum_eq_zero fun j _ => by
      rw [ite_eq_right_iff.mpr (fun h => False.elim ((Fin.succ_ne_zero j).symm h)), mul_zero]
  · intro i
    simp only [Fin.cases_succ, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i.succ ≠ j.succ := fun h => hji (Fin.succ_inj.mp h).symm
      simp [hne]
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))

private theorem differentiable_blowupMap (m : ℕ) : Differentiable ℂ (blowupMap m) := by
  have heq : blowupMap m = fun z : Cn (m + 1) =>
      z 0 • Cn.e 0 + ∑ j : Fin m, (z 0 * z j.succ) • Cn.e j.succ := by
    funext z; exact blowupMap_eq_sum m z
  rw [heq]
  have hcoord : ∀ i : Fin (m + 1), Differentiable ℂ (fun z : Cn (m + 1) => z i) :=
    fun i => (EuclideanSpace.proj (𝕜 := ℂ) i).differentiable
  refine ((hcoord 0).smul_const (Cn.e 0)).add ?_
  refine Differentiable.fun_sum fun j _ => ?_
  exact ((hcoord 0).mul (hcoord j.succ)).smul_const (Cn.e j.succ)

private theorem continuous_blowupMap (m : ℕ) : Continuous (blowupMap m) :=
  (differentiable_blowupMap m).continuous

private theorem blowupMap_zero (m : ℕ) : blowupMap m 0 = 0 := by
  apply Cn.ext
  intro k
  change Fin.cases ((0 : Cn (m + 1)) 0)
    (fun j => (0 : Cn (m + 1)) 0 * (0 : Cn (m + 1)) j.succ) k = (0 : Cn (m + 1)) k
  refine Fin.cases ?_ ?_ k <;> simp

private theorem blowupMap_combine1 (m : ℕ) (t : ℂ) (y : Cn m) :
    blowupMap m (combine1 t y) = combine1 t (t • y) := by
  apply Cn.ext
  intro k
  refine Fin.cases ?_ (fun j => ?_) k
  · rfl
  · change t * y j = (t • y) j
    rfl

private theorem isComplexManifoldAt_of_localBiholo {n k d : ℕ}
    {X : Set (Cn n)} {Y : Set (Cn k)} {U : Set (Cn n)} {V : Set (Cn k)}
    (σ : Cn n → Cn k) (τ : Cn k → Cn n)
    (hUo : IsOpen U) (hVo : IsOpen V)
    (hσ : DifferentiableOn ℂ σ U) (hτ : DifferentiableOn ℂ τ V)
    (hmap : Set.MapsTo σ U V)
    (hleft : ∀ z ∈ U, τ (σ z) = z) (hright : ∀ x ∈ V, σ (τ x) = x)
    (hXY : ∀ z ∈ U, z ∈ X ↔ σ z ∈ Y)
    {p : Cn n} (hpU : p ∈ U) (hman : IsComplexManifoldAt d X p) :
    IsComplexManifoldAt d Y (σ p) := by
  obtain ⟨hpX, W, O, φ, ψ, hWo, hpW, hOo, hφ, hψ, himg, hleft_c⟩ := hman
  let W' : Set (Cn k) := V ∩ τ ⁻¹' (W ∩ U)
  have hW'o : IsOpen W' := hτ.continuousOn.isOpen_inter_preimage hVo (hWo.inter hUo)
  have hσpW' : σ p ∈ W' :=
    ⟨hmap hpU, by change τ (σ p) ∈ W ∩ U; rw [hleft p hpU]; exact ⟨hpW, hpU⟩⟩
  let O' : Set (Cn d) := O ∩ φ ⁻¹' U
  have hO'o : IsOpen O' := hφ.continuousOn.isOpen_inter_preimage hOo hUo
  have hφ' : DifferentiableOn ℂ (fun u => σ (φ u)) O' :=
    hσ.comp (hφ.mono Set.inter_subset_left) fun _ hu => hu.2
  have hψ' : DifferentiableOn ℂ (fun y => ψ (τ y)) W' :=
    hψ.comp (hτ.mono Set.inter_subset_left) fun _ hy => hy.2.1
  refine ⟨(hXY p hpU).mp hpX, W', O', fun u => σ (φ u), fun y => ψ (τ y),
    hW'o, hσpW', hO'o, hφ', hψ', ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨u, huO', rfl⟩
      have hφ_XW : φ u ∈ X ∩ W := himg ▸ ⟨u, huO'.1, rfl⟩
      exact ⟨(hXY _ huO'.2).mp hφ_XW.1, hmap huO'.2,
        by change τ (σ (φ u)) ∈ W ∩ U; rw [hleft _ huO'.2]; exact ⟨hφ_XW.2, huO'.2⟩⟩
    · rintro ⟨hyY, hyV, hτW, hτU⟩
      have hτX : τ y ∈ X := (hXY (τ y) hτU).mpr (by rwa [hright y hyV])
      have hmem : τ y ∈ φ '' O := himg.symm ▸ ⟨hτX, hτW⟩
      obtain ⟨u, huO, hu_eq⟩ := hmem
      exact ⟨u, ⟨huO, show φ u ∈ U by rw [hu_eq]; exact hτU⟩,
        by dsimp only; rw [hu_eq, hright y hyV]⟩
  · intro u huO'
    dsimp only
    rw [hleft _ huO'.2, hleft_c u huO'.1]

private theorem ofSet_biUnion_finset {n : ℕ} {z₀ : Cn n} {ι : Type*} (S : Finset ι)
    (F : ι → Set (Cn n)) :
    (SetGerm.ofSet (⋃ i ∈ S, F i) : SetGerm n z₀) = S.sup (fun i => SetGerm.ofSet (F i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sup_insert, SetGerm.ofSet_union, ih]

private theorem subBase_finset_sup {n : ℕ} {z₀ : Cn n} {ι : Type*} (S : Finset ι)
    (G : ι → SetGerm n z₀) :
    (S.sup G).subBase = S.sup (fun i => (G i).subBase) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sup_insert, Finset.sup_insert, subBase_sup, ih]

private theorem tangentCone_finset_sup_set {n : ℕ} {ι : Type*} (S : Finset ι)
    (F : ι → SetGerm0 n) :
    C87.W6.tangentCone (S.sup F) = ⋃ i ∈ S, C87.W6.tangentCone (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert, tangentCone_sup, ih]

private theorem mem_coordKernelLq_one_iff {m : ℕ} (z : Cn (m + 1)) :
    z ∈ (coordKernelLq (m + 1) 1 : Set (Cn (m + 1))) ↔ z 0 = 0 := by
  rw [SetLike.mem_coe, mem_coordKernelLq_iff]
  exact ⟨fun h => h 0 Nat.zero_lt_one, fun h k hk => by
    have hk0 : k = 0 := Fin.ext (Nat.lt_one_iff.mp hk)
    subst hk0; exact h⟩

private theorem finrank_coordKernelLq_one (m : ℕ) :
    Module.finrank ℂ (coordKernelLq (m + 1) 1) = m := by
  let L : Cn (m + 1) →ₗ[ℂ] Cn 1 := (projFirst 1 (n := m + 1)).toLinearMap
  have hsurj : Function.Surjective L := fun t => by
    refine ⟨combine1 (t 0) 0, ?_⟩
    apply Cn.ext; intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi; rfl
  have hrange : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hker : LinearMap.ker L = coordKernelLq (m + 1) 1 := rfl
  have hsum := LinearMap.finrank_range_add_finrank_ker L
  rw [hrange, finrank_top, hker] at hsum
  have h1 : Module.finrank ℂ (Cn 1) = 1 := by simp [Cn]
  have h2 : Module.finrank ℂ (Cn (m + 1)) = m + 1 := by simp [Cn]
  rw [h1, h2] at hsum
  omega

private theorem repFn_ev_zero_cp {n : ℕ} :
    (0 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℂ) :=
  Filter.Germ.coe_eq.mp (0 : HoloGerm n).coe_repFn

private theorem repFn_ev_one_cp {n : ℕ} :
    (1 : HoloGerm n).repFn =ᶠ[𝓝 (0 : Cn n)] fun _ => (1 : ℂ) :=
  Filter.Germ.coe_eq.mp (1 : HoloGerm n).coe_repFn

private theorem repFn_ev_add_cp {n : ℕ} (a b : HoloGerm n) :
    (a + b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z + b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a + b).coe_repFn]
  change a.1 + b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) + ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_ev_mul_cp {n : ℕ} (a b : HoloGerm n) :
    (a * b).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn z * b.repFn z := by
  rw [← Filter.Germ.coe_eq, (a * b).coe_repFn]
  change a.1 * b.1 = (↑a.repFn : Filter.Germ (𝓝 (0 : Cn n)) ℂ) * ↑b.repFn
  rw [a.coe_repFn, b.coe_repFn]

private theorem repFn_ev_pow_cp {n : ℕ} (a : HoloGerm n) (k : ℕ) :
    (a ^ k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => (a.repFn z) ^ k := by
  induction k with
  | zero => simpa using repFn_ev_one_cp
  | succ k ih =>
    filter_upwards [repFn_ev_mul_cp (a ^ k) a, ih] with z hm hp
    rw [pow_succ, pow_succ, hm, hp]

private theorem repFn_ev_sum_cp {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → HoloGerm n) :
    (∑ i ∈ s, f i).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => ∑ i ∈ s, (f i).repFn z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using repFn_ev_zero_cp
  | @insert i s hi ih =>
    filter_upwards [repFn_ev_add_cp (f i) (∑ j ∈ s, f j), ih] with z ha hs
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ha, hs]

private theorem repFn_ev_embedUp_cp {q n : ℕ} (hq : q ≤ n) (a : HoloGerm q) :
    (embedHoloGermUp hq a).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => a.repFn (projFirst q z) :=
  Filter.Germ.coe_eq.mp (embedHoloGermUp hq a).coe_repFn

private theorem repFn_ev_coord_cp {n : ℕ} (k : Fin n) :
    (coordGerm n k).repFn =ᶠ[𝓝 (0 : Cn n)] fun z => z k :=
  Filter.Germ.coe_eq.mp (coordGerm n k).coe_repFn

private theorem repFn_ev_polyToHoloGermAt_cp {q n : ℕ} (hq : q ≤ n) (j : Fin (n - q))
    (P : Polynomial (HoloGerm q)) :
    (polyToHoloGermAt hq j P).repFn =ᶠ[𝓝 (0 : Cn n)]
      fun z => (polyEvalAt P (projFirst q z)).eval (projRest q z j) := by
  change (Polynomial.eval₂ (embedHoloGermUp hq).toRingHom
    (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) P).repFn =ᶠ[𝓝 (0 : Cn n)] _
  rw [Polynomial.eval₂_eq_sum_range]
  have hsum := repFn_ev_sum_cp (Finset.range (P.natDegree + 1))
    (fun k => (embedHoloGermUp hq).toRingHom (P.coeff k) *
      (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k)
  have hterm : ∀ k ∈ Finset.range (P.natDegree + 1),
      ((embedHoloGermUp hq).toRingHom (P.coeff k) *
        (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) * (projRest q z j) ^ k := fun k _ => by
    have hm := repFn_ev_mul_cp ((embedHoloGermUp hq).toRingHom (P.coeff k))
      ((coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k)
    have he : ((embedHoloGermUp hq).toRingHom (P.coeff k)).repFn =ᶠ[𝓝 (0 : Cn n)]
        fun z => (P.coeff k).repFn (projFirst q z) := repFn_ev_embedUp_cp hq (P.coeff k)
    have hp := repFn_ev_pow_cp (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) k
    have hc := repFn_ev_coord_cp (n := n) ⟨q + j.val, by have := j.isLt; omega⟩
    filter_upwards [hm, he, hp, hc] with z hzm hze hzp hzc
    rw [hzm, hze, hzp, hzc]
    rfl
  have hfin : ∀ᶠ z in 𝓝 (0 : Cn n),
      ∀ k ∈ Finset.range (P.natDegree + 1),
        ((embedHoloGermUp hq).toRingHom (P.coeff k) *
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k).repFn z =
          (P.coeff k).repFn (projFirst q z) * (projRest q z j) ^ k :=
    (Filter.eventually_all_finset _).mpr hterm
  filter_upwards [hsum, hfin] with z hzs hzk
  rw [hzs]
  calc ∑ k ∈ Finset.range (P.natDegree + 1),
        ((embedHoloGermUp hq).toRingHom (P.coeff k) *
          (coordGerm n ⟨q + j.val, by have := j.isLt; omega⟩) ^ k).repFn z
      = ∑ k ∈ Finset.range (P.natDegree + 1),
          (P.coeff k).repFn (projFirst q z) * (projRest q z j) ^ k :=
        Finset.sum_congr rfl fun k hk => hzk k hk
    _ = (polyEvalAt P (projFirst q z)).eval (projRest q z j) := by
        simp [polyEvalAt, Polynomial.eval_finsetSum]

private theorem polyEvalAt_ne_zero_of_monic_ev_cp {q : ℕ} {P : Polynomial (HoloGerm q)}
    (hP : P.Monic) : ∀ᶠ z' in 𝓝 (0 : Cn q), polyEvalAt P z' ≠ 0 := by
  have hlead : P.coeff P.natDegree = 1 := hP.leadingCoeff
  filter_upwards [repFn_ev_one_cp (n := q)] with z' h1 h0
  have hcoeff : (polyEvalAt P z').coeff P.natDegree = 1 := by
    rw [polyEvalAt, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_self, ↓reduceIte, hlead, h1]
  rw [h0, Polynomial.coeff_zero] at hcoeff
  exact one_ne_zero hcoeff.symm

private theorem dense_sdiff_zero_coord_of_isIrred {m : ℕ}
    {K : SetGerm0 (m + 1)} (hK : K.IsIrreducibleAnalyticGerm)
    (hK_nle : ¬ K ≤ SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0})
    {K_rep : Set (Cn (m + 1))} (hK_rep : SetGerm.ofSet K_rep = K) :
    ∃ U₀ : Set (Cn (m + 1)), IsOpen U₀ ∧ (0 : Cn (m + 1)) ∈ U₀ ∧
      K_rep ∩ U₀ ⊆ closure {w ∈ K_rep ∩ U₀ | w 0 ≠ 0} := by
  classical
  let p : Ideal (HoloGerm (m + 1)) := vanishingIdeal K
  have hp : p.IsPrime := isPrime_vanishingIdeal hK
  let g0 : HoloGerm (m + 1) := coordGerm (m + 1) 0
  have hg0_zero : g0.zeroGerm = SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} := by
    rw [HoloGerm.zeroGerm, SetGerm.ofSet_eq_iff]
    exact (repFn_ev_coord_cp (n := m + 1) 0).mono fun z hz => propext (by
      change (coordGerm (m + 1) 0).repFn z = 0 ↔ z 0 = 0
      rw [hz])
  have hg0_not : g0 ∉ p := fun hg0 => hK_nle <| by
    rw [← hg0_zero]
    exact mem_vanishingIdeal_iff.mp hg0
  obtain ⟨D⟩ := prime_ideal_parametrization hp
  let p' : Ideal (HoloGerm (m + 1)) := D.p'
  have hp' : p'.IsPrime := hp.comap _
  let e : HoloGerm (m + 1) ≃+* HoloGerm (m + 1) := (comapCLEHoloGerm D.A).toRingEquiv
  let f0 : HoloGerm (m + 1) := e.symm g0
  have hf0_not : f0 ∉ p' := fun hf0 => hg0_not <| by
    have hf0' : e f0 ∈ p := hf0
    simpa [f0] using hf0'
  let φ_alg : HoloGerm D.q →+* HoloGerm (m + 1) ⧸ p' :=
    (Ideal.Quotient.mk p').comp (embedHoloGermUp D.hq_le).toRingHom
  let _ : Algebra (HoloGerm D.q) (HoloGerm (m + 1) ⧸ p') := φ_alg.toAlgebra
  have _ : IsDomain (HoloGerm D.q) := instIsDomainHoloGerm D.q
  have _ : IsDomain (HoloGerm (m + 1) ⧸ p') := Ideal.Quotient.isDomain p'
  have _ : Module.Finite (HoloGerm D.q) (HoloGerm (m + 1) ⧸ p') := D.finite_base
  let Q : Ideal (HoloGerm (m + 1) ⧸ p') := Ideal.span ({Ideal.Quotient.mk p' f0} : Set _)
  have hx_ne : Ideal.Quotient.mk p' f0 ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hf0_not
  have h_under_ne : Q.under (HoloGerm D.q) ≠ ⊥ :=
    Ideal.under_ne_bot_of_integral_mem (R := HoloGerm D.q) hx_ne (Ideal.subset_span rfl)
      (Algebra.IsIntegral.isIntegral _)
  obtain ⟨h, hh_mem, hh_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h_under_ne
  change Ideal.Quotient.mk p' (embedHoloGermUp D.hq_le h) ∈ Q at hh_mem
  rw [Ideal.mem_span_singleton] at hh_mem
  obtain ⟨q_el, hq_el⟩ := hh_mem
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q_el
  let r : HoloGerm (m + 1) := embedHoloGermUp D.hq_le h - f0 * a
  have hr_mem : r ∈ p' := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hq_el, sub_self]
  let K' : SetGerm0 (m + 1) := SetGerm.mapCLE D.A K
  have hK'_irr : K'.IsIrreducibleAnalyticGerm := (isIrreducibleAnalyticGerm_mapCLE_iff D.A K).mpr hK
  have hK'_eq_Z : idealZeroGerm p' = K' := by
    change idealZeroGerm (p.comap (comapCLEHoloGerm D.A).toRingHom) = _
    rw [idealZeroGerm_comap_comapCLE, idealZeroGerm_vanishingIdeal hK.1]
  have hK'_dim : K'.dim = D.q := by
    have h1 : K'.dimWithBot = (D.q : WithBot ℕ) := by
      dsimp only [K']
      rw [dimWithBot_mapCLE, ← idealZeroGerm_vanishingIdeal hK.1]
      exact dimWithBot_idealZeroGerm_of_primeParam hp D
    have h2 : K'.dimWithBot = (K'.dim : WithBot ℕ) :=
      dimWithBot_eq_coe_dim_of_ne_bot (isComplexManifoldAt_dense_of_isIrreducible hK'_irr).1
    exact WithBot.coe_eq_coe.mp (h2.symm.trans h1)
  let Y' : Set (Cn (m + 1)) := D.A '' K_rep
  have hY'_eq : SetGerm.ofSet Y' = K' := by
    dsimp only [Y', K']
    rw [← hK_rep, SetGerm.mapCLE_ofSet]
  have hr_van : r ∈ vanishingIdeal K' := by
    rw [← hK'_eq_Z, ruckert_nullstellensatz]
    exact Ideal.le_radical hr_mem
  have hp'_le_P : ∀ j : Fin (m + 1 - D.q), polyToHoloGermAt D.hq_le j (D.P_coord j) ∈ vanishingIdeal K' := by
    intro j
    rw [← hK'_eq_Z, ruckert_nullstellensatz]
    exact Ideal.le_radical (D.hP_coord_mem j)
  have hf0_zeroGerm : f0.zeroGerm = SetGerm.mapCLE D.A (SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0}) := by
    have hsp : (Ideal.span ({g0} : Set (HoloGerm (m + 1)))).comap e.toRingHom =
        Ideal.span ({f0} : Set (HoloGerm (m + 1))) := by
      ext x
      simp only [Ideal.mem_comap, Ideal.mem_span_singleton]
      constructor
      · rintro ⟨c, hc⟩
        refine ⟨e.symm c, ?_⟩
        apply e.injective
        change e.toRingHom x = e.toRingHom (f0 * e.symm c)
        rw [hc, map_mul]
        change g0 * c = e f0 * e (e.symm c)
        rw [e.apply_symm_apply, e.apply_symm_apply]
      · rintro ⟨c, hc⟩
        refine ⟨e c, ?_⟩
        change e x = g0 * e c
        rw [hc, map_mul]
        congr 1
        exact e.apply_symm_apply g0
    have h1 : idealZeroGerm (Ideal.span ({f0} : Set (HoloGerm (m + 1)))) = f0.zeroGerm :=
      idealZeroGerm_span_singleton f0
    have h2 : idealZeroGerm (Ideal.span ({g0} : Set (HoloGerm (m + 1)))) = g0.zeroGerm :=
      idealZeroGerm_span_singleton g0
    rw [← h1, ← hsp]
    change idealZeroGerm ((Ideal.span ({g0} : Set (HoloGerm (m + 1)))).comap
      (comapCLEHoloGerm D.A).toRingHom) = _
    rw [idealZeroGerm_comap_comapCLE, h2, hg0_zero]
  have hev_h : ∀ᶠ w in 𝓝 (0 : Cn (m + 1)),
      w ∈ Y' → h.repFn (projFirst D.q w) = f0.repFn w * a.repFn w := by
    have hr_le : SetGerm.ofSet Y' ≤ r.zeroGerm := by
      rw [hY'_eq]
      exact mem_vanishingIdeal_iff.mp hr_van
    rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hr_le
    have hadd_eq : f0 * a + r = embedHoloGermUp D.hq_le h := by
      dsimp only [r]; ring
    have hev_sum : (embedHoloGermUp D.hq_le h).repFn =ᶠ[𝓝 (0 : Cn (m + 1))]
        fun w => f0.repFn w * a.repFn w + r.repFn w := by
      have ha1 := repFn_ev_add_cp (f0 * a) r
      have hm1 := repFn_ev_mul_cp f0 a
      rw [hadd_eq] at ha1
      filter_upwards [ha1, hm1] with w hwa hwm
      rw [hwa, hwm]
    filter_upwards [hr_le, repFn_ev_embedUp_cp D.hq_le h, hev_sum] with w hrw hemb hsum hwY
    rw [← hemb, hsum, hrw hwY, add_zero]
  have hev_f0 : ∀ᶠ w in 𝓝 (0 : Cn (m + 1)),
      w ∈ D.A '' {z : Cn (m + 1) | z 0 = 0} → f0.repFn w = 0 := by
    have hle : SetGerm.ofSet (D.A '' {z : Cn (m + 1) | z 0 = 0}) ≤ f0.zeroGerm := by
      rw [hf0_zeroGerm, SetGerm.mapCLE_ofSet]
    rw [HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hle
    exact hle
  have hev_P : ∀ᶠ w in 𝓝 (0 : Cn (m + 1)), ∀ j : Fin (m + 1 - D.q),
      w ∈ Y' → (polyEvalAt (D.P_coord j) (projFirst D.q w)).eval (projRest D.q w j) = 0 :=
    Filter.eventually_all.mpr fun j => by
      have hle := mem_vanishingIdeal_iff.mp (hp'_le_P j)
      rw [← hY'_eq, HoloGerm.zeroGerm, SetGerm.ofSet_le_iff] at hle
      filter_upwards [hle, repFn_ev_polyToHoloGermAt_cp D.hq_le j (D.P_coord j)] with w hw hrep hwY
      exact hrep ▸ hw hwY
  have hq_nhds : {z' : Cn D.q | z' ∈ h.repDom ∧
      ∀ j : Fin (m + 1 - D.q), polyEvalAt (D.P_coord j) z' ≠ 0} ∈ 𝓝 (0 : Cn D.q) :=
    Filter.inter_mem (h.isOpen_repDom.mem_nhds h.zero_mem_repDom)
      (Filter.eventually_all.mpr fun j => polyEvalAt_ne_zero_of_monic_ev_cp (D.hP_coord_dist j).monic)
  obtain ⟨ρ', hρ'_pos, hρ'_sub⟩ := Metric.mem_nhds_iff.mp hq_nhds
  let U' : Set (Cn D.q) := Metric.ball (0 : Cn D.q) ρ'
  have hU'_open : IsOpen U' := Metric.isOpen_ball
  have hU'_conv : Convex ℝ U' := convex_ball (0 : Cn D.q) ρ'
  have h0_U' : (0 : Cn D.q) ∈ U' := Metric.mem_ball_self hρ'_pos
  have hU'_dom : U' ⊆ h.repDom := fun z' hz' => (hρ'_sub hz').1
  have hU'_ne : ∀ z' ∈ U', ∀ j : Fin (m + 1 - D.q), polyEvalAt (D.P_coord j) z' ≠ 0 :=
    fun z' hz' => (hρ'_sub hz').2
  have hproj_nhds : projFirst D.q ⁻¹' U' ∈ 𝓝 (0 : Cn (m + 1)) := by
    have ht : Filter.Tendsto (projFirst D.q : Cn (m + 1) → Cn D.q) (𝓝 0) (𝓝 0) := by
      simpa using (projFirst D.q).continuous.continuousAt (x := (0 : Cn (m + 1))) |>.tendsto
    exact ht (hU'_open.mem_nhds h0_U')
  obtain ⟨U_sm, hU_smo, h0U_sm, hU_sm_dense⟩ :=
    (isComplexManifoldAt_dense_of_isIrreducible hK'_irr).2 Y' hY'_eq
  have hW_nhds : U_sm ∩ {w : Cn (m + 1) | projFirst D.q w ∈ U' ∧
      (w ∈ Y' → h.repFn (projFirst D.q w) = f0.repFn w * a.repFn w) ∧
      (w ∈ D.A '' {z : Cn (m + 1) | z 0 = 0} → f0.repFn w = 0) ∧
      (∀ j : Fin (m + 1 - D.q), w ∈ Y' →
        (polyEvalAt (D.P_coord j) (projFirst D.q w)).eval (projRest D.q w j) = 0)} ∈
      𝓝 (0 : Cn (m + 1)) :=
    Filter.inter_mem (hU_smo.mem_nhds h0U_sm)
      (Filter.inter_mem hproj_nhds (Filter.inter_mem hev_h (Filter.inter_mem hev_f0 hev_P)))
  obtain ⟨W_Y', hW_Y'_sub, hW_Y'_o, h0W_Y'⟩ := mem_nhds_iff.mp hW_nhds
  let U₀ : Set (Cn (m + 1)) := D.A ⁻¹' W_Y'
  have hU₀o : IsOpen U₀ := hW_Y'_o.preimage D.A.continuous
  have h0U₀ : (0 : Cn (m + 1)) ∈ U₀ := by simpa [U₀] using h0W_Y'
  refine ⟨U₀, hU₀o, h0U₀, fun z₀ hz₀ => ?_⟩
  rw [mem_closure_iff]
  intro N hNo hz₀N
  by_contra h_empty
  have hall_z : ∀ w ∈ K_rep ∩ (N ∩ U₀), w 0 = 0 := by
    intro w hw
    by_contra hw0
    exact h_empty ⟨w, hw.2.1, ⟨⟨hw.1, hw.2.2⟩, hw0⟩⟩
  let M : Set (Cn (m + 1)) := D.A '' (N ∩ U₀)
  have hMo : IsOpen M := (D.A.toHomeomorph.isOpenMap) _ (hNo.inter hU₀o)
  have hM_sub : M ⊆ W_Y' := by
    rintro w ⟨u, hu, rfl⟩
    exact hu.2
  have hDAz₀ : D.A z₀ ∈ Y' ∩ W_Y' := ⟨⟨z₀, hz₀.1, rfl⟩, hz₀.2⟩
  have hcl := hU_sm_dense W_Y' hW_Y'_o h0W_Y' (fun _ hw => (hW_Y'_sub hw).1) hDAz₀
  obtain ⟨p₀, hp₀M, hp₀_in, hp₀_man⟩ :=
    mem_closure_iff.mp hcl M hMo ⟨z₀, ⟨hz₀N, hz₀.2⟩, rfl⟩
  rw [hK'_dim] at hp₀_man
  obtain ⟨_, W, O, φ, ψ, hWo, hp₀W, hOo, hφ, hψ, himg, hleft⟩ := hp₀_man
  let W₁ : Set (Cn (m + 1)) := W ∩ M
  have hW₁o : IsOpen W₁ := hWo.inter hMo
  let O₁ : Set (Cn D.q) := {u ∈ O | φ u ∈ W₁}
  have hO₁o : IsOpen O₁ := hφ.continuousOn.isOpen_inter_preimage hOo hW₁o
  have hO₁ne : O₁.Nonempty := by
    have hp₀_im : p₀ ∈ φ '' O := himg.symm ▸ ⟨hp₀_in.1, hp₀W⟩
    obtain ⟨u₁, hu₁O, rfl⟩ := hp₀_im
    exact ⟨u₁, hu₁O, hp₀W, hp₀M⟩
  have hO₁_sub_O : O₁ ⊆ O := fun _ hu => hu.1
  have hmap₁ : Set.MapsTo φ O₁ W₁ := fun _ hu => hu.2
  have hφ₁ : DifferentiableOn ℂ φ O₁ := hφ.mono hO₁_sub_O
  have hψ₁ : DifferentiableOn ℂ ψ W₁ := hψ.mono Set.inter_subset_left
  have hleft₁ : ∀ u ∈ O₁, ψ (φ u) = u := fun u hu => hleft u hu.1
  have hφ_Y'W : ∀ u ∈ O₁, φ u ∈ Y' ∩ W_Y' := fun u hu =>
    ⟨(himg.subset ⟨u, hu.1, rfl⟩).1, hM_sub hu.2.2⟩
  have hφ_zero : ∀ u ∈ O₁, h.repFn (projFirst D.q (φ u)) = 0 := fun u hu => by
    have hφY := (hφ_Y'W u hu).1
    have hφW := hW_Y'_sub (hφ_Y'W u hu).2
    have hφM : φ u ∈ Y' ∩ M := ⟨hφY, hu.2.2⟩
    have hφ_im0 : φ u ∈ D.A '' {z : Cn (m + 1) | z 0 = 0} := by
      obtain ⟨w₁, hw₁K, hw₁_eq⟩ := hφM.1
      obtain ⟨w₂, hw₂NU, hw₂_eq⟩ := hφM.2
      have hw_eq : w₁ = w₂ := D.A.injective (hw₁_eq.trans hw₂_eq.symm)
      subst hw_eq
      exact ⟨w₁, hall_z w₁ ⟨hw₁K, hw₂NU⟩, hw₁_eq⟩
    rw [hφW.2.2.1 hφY, hφW.2.2.2.1 hφ_im0, zero_mul]
  have hfin₁ : ∀ z' : Cn D.q, ({u ∈ O₁ | projFirst D.q (φ u) = z'}).Finite := by
    intro z'
    by_cases hz'U' : z' ∈ U'
    · let rootSet : ∀ j : Fin (m + 1 - D.q), Set ℂ := fun j =>
        {w : ℂ | (polyEvalAt (D.P_coord j) z').eval w = 0}
      have hfin_j : ∀ j : Fin (m + 1 - D.q), (rootSet j).Finite := fun j =>
        (hU'_ne z' hz'U' j) |> fun hne =>
          ((polyEvalAt (D.P_coord j) z').roots.finite_toSet).subset fun w hw => by
            simpa [rootSet, Polynomial.mem_roots hne] using hw
      let prodSet : Set (Fin (m + 1 - D.q) → ℂ) := Set.univ.pi rootSet
      have hfin_prod : prodSet.Finite := Set.Finite.pi hfin_j
      let F_fib : Cn D.q → (Fin (m + 1 - D.q) → ℂ) := fun u j => projRest D.q (φ u) j
      have hF_inj : Set.InjOn F_fib {u ∈ O₁ | projFirst D.q (φ u) = z'} := by
        intro u₁ hu₁ u₂ hu₂ heq
        have hrest : projRest D.q (φ u₁) = projRest D.q (φ u₂) := Cn.ext fun j => congrFun heq j
        have hfirst : projFirst D.q (φ u₁) = projFirst D.q (φ u₂) := hu₁.2.trans hu₂.2.symm
        have hφ_eq : φ u₁ = φ u₂ := by
          rw [← combineCoords_proj (q := D.q) (φ u₁), ← combineCoords_proj (q := D.q) (φ u₂),
            hfirst, hrest]
        rw [← hleft₁ u₁ hu₁.1, ← hleft₁ u₂ hu₂.1, hφ_eq]
      have hF_maps : Set.MapsTo F_fib {u ∈ O₁ | projFirst D.q (φ u) = z'} prodSet := by
        intro u hu j _
        have hφu := hφ_Y'W u hu.1
        have hP := (hW_Y'_sub hφu.2).2.2.2.2 j hφu.1
        rwa [hu.2] at hP
      exact Set.Finite.of_finite_image (hfin_prod.subset hF_maps.image_subset) hF_inj
    · have hemp : {u ∈ O₁ | projFirst D.q (φ u) = z'} = ∅ := by
        ext u
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hu heq
        exact hz'U' (heq ▸ (hW_Y'_sub (hφ_Y'W u hu).2).2.1)
      rw [hemp]
      exact Set.finite_empty
  obtain ⟨_, u₀, _, B, hB_sub, hBo, hB_mem⟩ :=
    exists_open_image_or_infinite_fibre_of_holo (le_refl D.q) hO₁o hO₁ne hW₁o hφ₁ hψ₁ hmap₁ hleft₁ hfin₁
  let z'₀ : Cn D.q := projFirst D.q (φ u₀)
  have hz'₀_U' : z'₀ ∈ U' := by
    obtain ⟨u, huO₁, hu_eq⟩ := hB_sub hB_mem
    have hmem := (hW_Y'_sub (hφ_Y'W u huO₁).2).2.1
    change projFirst D.q (φ u₀) ∈ U'
    rw [← hu_eq]
    exact hmem
  have hev_z'₀ : h.repFn =ᶠ[𝓝 z'₀] 0 :=
    Filter.eventually_of_mem (hBo.mem_nhds hB_mem) fun z' hz' => by
      obtain ⟨u, huO₁, rfl⟩ := hB_sub hz'
      exact hφ_zero u huO₁
  have hU'_zero : Set.EqOn h.repFn 0 U' :=
    holo_eqOn_zero_of_convex hU'_open hU'_conv (h.differentiableOn_repFn.mono hU'_dom)
      hz'₀_U' hev_z'₀
  have hh_zero : h = 0 := by
    ext1
    rw [← h.coe_repFn, ← (0 : HoloGerm D.q).coe_repFn, Filter.Germ.coe_eq]
    filter_upwards [hU'_open.mem_nhds h0_U', repFn_ev_zero_cp (n := D.q)] with z' hz'U' hz0
    rw [hz0]
    exact hU'_zero hz'U'
  exact hh_ne hh_zero

theorem strictBlowup_of_irred_mem_e0 {m q : ℕ} (hq1 : 1 ≤ q) (hqm : q < m + 1)
    {V : SetGerm0 (m + 1)} (hV : V.IsIrreducibleAnalyticGerm)
    (hdim : V.dimWithBot = (q : WithBot ℕ)) (he0 : Cn.e 0 ∈ C87.W6.tangentCone V) :
    ∃ K : SetGerm0 (m + 1), K.IsIrreducibleAnalyticGerm ∧ K.dimWithBot = (q : WithBot ℕ) ∧
      K ⊓ SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} ≤
        SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0 ∧
          projRest 1 z ∈ {y : Cn m | combine1 1 y ∈ C87.W6.tangentCone V}} := by
  classical
  let _ := hq1
  obtain ⟨U_V, V_rep, h0U_V, ha_V, hV_rep_eq⟩ := hV.1
  have h0V_rep : (0 : Cn (m + 1)) ∈ V_rep := by
    have hm : (SetGerm.ofSet V_rep : SetGerm0 (m + 1)).MemBase := by
      rw [hV_rep_eq]
      exact hV.1.memBase_of_ne_bot hV.2.1
    rwa [SetGerm.memBase_ofSet] at hm
  let U_tot : Set (Cn (m + 1)) := blowupMap m ⁻¹' U_V
  let X_tot : Set (Cn (m + 1)) := blowupMap m ⁻¹' V_rep
  have hU_toto : IsOpen U_tot := ha_V.1.preimage (continuous_blowupMap m)
  have h0U_tot : (0 : Cn (m + 1)) ∈ U_tot := by
    change blowupMap m 0 ∈ U_V
    rwa [blowupMap_zero]
  have ha_tot : IsAnalyticSet U_tot X_tot := by
    refine ⟨hU_toto, Set.preimage_mono ha_V.2.1, fun p hp => ?_⟩
    obtain ⟨W, hWo, hpW, hWU, k, f, hf, hXW⟩ := ha_V.2.2 (blowupMap m p) hp
    refine ⟨blowupMap m ⁻¹' W, hWo.preimage (continuous_blowupMap m), hpW,
      Set.preimage_mono hWU, k, fun i z => f i (blowupMap m z), ?_, ?_⟩
    · intro i
      exact (hf i).comp (differentiable_blowupMap m).differentiableOn fun _ hz => hz
    · ext z
      simp only [X_tot, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hzV, hzW⟩
        have hz_mem : blowupMap m z ∈ V_rep ∩ W := ⟨hzV, hzW⟩
        rw [hXW] at hz_mem
        exact ⟨hzW, hz_mem.2⟩
      · rintro ⟨hzW, hfz⟩
        have hz_mem : blowupMap m z ∈ {w ∈ W | ∀ i, f i w = 0} := ⟨hzW, hfz⟩
        rw [← hXW] at hz_mem
        exact ⟨hz_mem.1, hzW⟩
  let Z_total : SetGerm0 (m + 1) := SetGerm.ofSet X_tot
  have hZ_ana : Z_total.IsAnalyticGerm := ⟨U_tot, X_tot, h0U_tot, ha_tot, rfl⟩
  let H₀ : SetGerm0 (m + 1) := SetGerm.ofSet (coordKernelLq (m + 1) 1 : Set (Cn (m + 1)))
  have hH₀_irr : H₀.IsIrreducibleAnalyticGerm := SetGerm.isIrreducibleAnalyticGerm_submodule _
  have hH₀_dim : H₀.dimWithBot = (m : WithBot ℕ) := by
    dsimp only [H₀]
    rw [SetGerm.dimWithBot_submodule, finrank_coordKernelLq_one]
  have hH₀_eq_set : H₀ = SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} := by
    dsimp only [H₀]
    congr 1; ext z
    exact mem_coordKernelLq_one_iff z
  have hH₀_le : H₀ ≤ Z_total := by
    rw [hH₀_eq_set]
    change SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} ≤ SetGerm.ofSet X_tot
    rw [SetGerm.ofSet_le_iff]
    refine Filter.Eventually.of_forall fun z hz0 => ?_
    have hb0 : blowupMap m z = 0 := by
      apply Cn.ext; intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact hz0
      · change z 0 * z j.succ = 0
        rw [hz0, zero_mul]
    change blowupMap m z ∈ V_rep
    rwa [hb0]
  have hZ_ne_top : Z_total ≠ ⊤ := by
    intro htop
    have huniv : ∀ᶠ z in 𝓝 (0 : Cn (m + 1)), z ∈ X_tot := by
      have hle : (⊤ : SetGerm0 (m + 1)) ≤ Z_total := by rw [htop]
      change SetGerm.ofSet (Set.univ : Set (Cn (m + 1))) ≤ Z_total at hle
      rw [SetGerm.ofSet_le_iff] at hle
      exact hle.mono fun z hz => hz (Set.mem_univ z)
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhds_iff.mp huniv
    obtain ⟨_, hV_dense⟩ := isComplexManifoldAt_dense_of_isIrreducible hV
    obtain ⟨U_Vsm, hU_Vsmo, h0U_Vsm, hU_Vsm_dense⟩ := hV_dense V_rep hV_rep_eq
    obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp (hU_Vsmo.mem_nhds h0U_Vsm)
    let c : ℂ := ((min ρ r₀ / 2 : ℝ) : ℂ)
    have hc_pos : 0 < min ρ r₀ / 2 := by positivity
    have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc_pos)
    let ce0 : Cn (m + 1) := c • Cn.e 0
    have hce0_norm : ‖ce0‖ = min ρ r₀ / 2 := by
      rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
    let τ : Cn (m + 1) → Cn (m + 1) := fun x => combine1 (x 0) ((x 0)⁻¹ • projRest 1 x)
    have hτ_cont : ContinuousAt τ ce0 := by
      have h0c : ce0 0 = c := by simp [ce0]
      have h_proj0 : ContinuousAt (fun x : Cn (m + 1) => x 0) ce0 :=
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).continuous.continuousAt
      have h_inv : ContinuousAt (fun x : Cn (m + 1) => (x 0)⁻¹) ce0 :=
        h_proj0.inv₀ (by rw [h0c]; exact hc0)
      have h_rest : ContinuousAt (projRest 1 : Cn (m + 1) → Cn m) ce0 :=
        (projRest 1).continuous.continuousAt
      exact (combine1CLM m).continuous.continuousAt.comp
        (h_proj0.prodMk (h_inv.smul h_rest))
    have hτ_ce0 : τ ce0 = ce0 := by
      apply Cn.ext; intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · rfl
      · change ((ce0 0)⁻¹ • projRest 1 ce0) j = ce0 j.succ
        simp [ce0, projRest]
    have hce0_ballρ : ce0 ∈ Metric.ball (0 : Cn (m + 1)) ρ := by
      rw [Metric.mem_ball, dist_zero_right, hce0_norm]
      exact lt_of_lt_of_le (half_lt_self (lt_min hρ_pos hr₀_pos)) (min_le_left ρ r₀)
    have hce0_ballr₀ : ce0 ∈ Metric.ball (0 : Cn (m + 1)) r₀ := by
      rw [Metric.mem_ball, dist_zero_right, hce0_norm]
      exact lt_of_lt_of_le (half_lt_self (lt_min hρ_pos hr₀_pos)) (min_le_right ρ r₀)
    have h_ball : ∀ᶠ x in 𝓝 ce0, x ∈ Metric.ball (0 : Cn (m + 1)) r₀ :=
      Metric.isOpen_ball.mem_nhds hce0_ballr₀
    have h_ne0 : ∀ᶠ x in 𝓝 ce0, x 0 ≠ 0 :=
      ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).continuous.continuousAt).eventually_ne
        (by simp [ce0, hc0])
    have h_τ : ∀ᶠ x in 𝓝 ce0, τ x ∈ Metric.ball (0 : Cn (m + 1)) ρ :=
      hτ_cont.eventually (Metric.isOpen_ball.mem_nhds (by rw [hτ_ce0]; exact hce0_ballρ))
    obtain ⟨W_nbd, hW_sub, hW_o, hce0_W⟩ := mem_nhds_iff.mp (h_ball.and (h_ne0.and h_τ))
    have hW_Vrep : W_nbd ⊆ V_rep := fun x hx => by
      have hx_in := hW_sub hx
      have hτX : τ x ∈ X_tot := hρ_ball hx_in.2.2
      have hxb : blowupMap m (τ x) = x := by
        dsimp only [τ]
        rw [blowupMap_combine1, smul_smul, mul_inv_cancel₀ hx_in.2.1, one_smul, combine1_projRest]
      change blowupMap m (τ x) ∈ V_rep at hτX
      rwa [hxb] at hτX
    have hce0_V : ce0 ∈ V_rep ∩ U_Vsm := ⟨hW_Vrep hce0_W, hr₀_ball hce0_ballr₀⟩
    have hcl := hU_Vsm_dense U_Vsm hU_Vsmo h0U_Vsm Set.Subset.rfl hce0_V
    obtain ⟨p, hpW, ⟨_, _⟩, hp_Vman⟩ := mem_closure_iff.mp hcl W_nbd hW_o hce0_W
    have hp_amb : IsComplexManifoldAt (m + 1) V_rep p := by
      refine ⟨hW_Vrep hpW, W_nbd, W_nbd, id, id, hW_o, hpW, hW_o,
        differentiableOn_id, differentiableOn_id, ?_, fun _ _ => rfl⟩
      simp [Set.inter_eq_right.mpr hW_Vrep]
    have hdim_V : V.dim = q := by
      have hne : V.dimWithBot ≠ ⊥ := by rw [hdim]; simp
      have h1 : (V.dim : WithBot ℕ) = (q : WithBot ℕ) := by
        rw [← dimWithBot_eq_coe_dim_of_ne_bot hne, hdim]
      exact WithBot.coe_eq_coe.mp h1
    rw [hdim_V] at hp_Vman
    have hqm_eq : q = m + 1 := IsComplexManifoldAt.unique_dim hp_Vman hp_amb
    omega
  obtain ⟨hfin, hsup, _, _⟩ := analyticGerms_core_decomp_std Z_total hZ_ana
  have hH₀_mem : H₀ ∈ hfin.toFinset := by
    have hle : H₀ ≤ hfin.toFinset.sup id := hsup ▸ hH₀_le
    obtain ⟨C, hC, hH₀C⟩ := irred_le_of_le_finset_sup hH₀_irr hfin.toFinset id
      (fun W hW => (hfin.mem_toFinset.mp hW).1.1) hle
    by_cases heq : H₀ = C
    · rwa [heq]
    · have hC_comp := hfin.mem_toFinset.mp hC
      have hlt := dimWithBot_lt_of_irred_lt hC_comp.1 hH₀_irr (lt_of_le_of_ne hH₀C heq)
      rw [hH₀_dim] at hlt
      have hC_ne : C.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hC_comp.1).1
      have hC_coe : C.dimWithBot = (C.dim : WithBot ℕ) := dimWithBot_eq_coe_dim_of_ne_bot hC_ne
      have hC_le : C.dim ≤ m + 1 := (hasDimNear_dim_of_ne_bot hC_ne).le_ambient
      have hC_gt : m < C.dim := by
        rw [hC_coe] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      have hC_eq : C.dim = m + 1 := by omega
      have hC_dim_top : C.dimWithBot = ((m + 1 : ℕ) : WithBot ℕ) := by rw [hC_coe, hC_eq]
      have hC_top : C = ⊤ := eq_top_of_isAnalyticGerm_dimWithBot_eq_ambient hC_comp.1.1 hC_dim_top
      have hZ_top : Z_total = ⊤ := top_le_iff.mp (hC_top ▸ hC_comp.2.1)
      exact False.elim (hZ_ne_top hZ_top)
  let M_strict : Finset (SetGerm0 (m + 1)) := hfin.toFinset.erase H₀
  have hM_ne : M_strict.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hZ_le_H₀ : Z_total ≤ H₀ := by
      rw [hsup]
      refine Finset.sup_le fun C hC => ?_
      have hCH₀ : C = H₀ := by
        by_contra hne
        have hmem : C ∈ M_strict := Finset.mem_erase.mpr ⟨hne, hC⟩
        rw [hemp] at hmem
        exact Finset.notMem_empty C hmem
      rw [hCH₀]
      exact le_rfl
    rw [hH₀_eq_set] at hZ_le_H₀
    change SetGerm.ofSet X_tot ≤ SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} at hZ_le_H₀
    rw [SetGerm.ofSet_le_iff] at hZ_le_H₀
    have he0' : Cn.e 0 ∈ C87.W6.tangentCone (SetGerm.ofSet V_rep) := by
      rwa [hV_rep_eq]
    change Cn.e 0 ∈ tangentConeSet V_rep at he0'
    obtain ⟨x, c, hx, hx0, hcx⟩ := he0'
    have hcx0 : Filter.Tendsto (fun ν => (c ν • x ν) 0) Filter.atTop (𝓝 (1 : ℂ)) := by
      have h := ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).continuous.continuousAt.tendsto).comp hcx
      simpa [Function.comp_def] using h
    have hrest : Filter.Tendsto (fun ν => projRest 1 (c ν • x ν)) Filter.atTop (𝓝 (0 : Cn m)) := by
      have h := ((projRest 1 (n := m + 1)).continuous.continuousAt.tendsto).comp hcx
      change Filter.Tendsto (fun ν => projRest 1 (c ν • x ν)) Filter.atTop
        (𝓝 (projRest 1 (Cn.e 0 : Cn (m + 1)))) at h
      rwa [projRest_e0] at h
    have hev_ne : ∀ᶠ ν in Filter.atTop, (c ν • x ν) 0 ≠ 0 := hcx0.eventually_ne one_ne_zero
    let z_seq : ℕ → Cn (m + 1) := fun ν => combine1 (x ν 0) ((x ν 0)⁻¹ • projRest 1 (x ν))
    have hz_tend : Filter.Tendsto z_seq Filter.atTop (𝓝 (0 : Cn (m + 1))) := by
      have hx00 : Filter.Tendsto (fun ν => x ν 0) Filter.atTop (𝓝 (0 : ℂ)) := by
        have h := ((EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).continuous.continuousAt.tendsto).comp hx0
        simpa [Function.comp_def] using h
      have hrest_z : Filter.Tendsto (fun ν => (x ν 0)⁻¹ • projRest 1 (x ν)) Filter.atTop (𝓝 (0 : Cn m)) := by
        have hinv : Filter.Tendsto (fun ν => ((c ν • x ν) 0)⁻¹) Filter.atTop (𝓝 (1 : ℂ)⁻¹) :=
          hcx0.inv₀ one_ne_zero
        have hprod := hinv.smul hrest
        rw [inv_one, one_smul] at hprod
        refine hprod.congr' ?_
        filter_upwards [hev_ne] with ν hν
        have hcx_eq : (c ν • x ν) 0 = c ν * x ν 0 := rfl
        have hc0 : c ν ≠ 0 := left_ne_zero_of_mul (hcx_eq ▸ hν)
        rw [map_smul, smul_smul, hcx_eq, mul_inv]
        congr 1
        field_simp [hc0]
      have hprod' : Filter.Tendsto (fun ν => (x ν 0, (x ν 0)⁻¹ • projRest 1 (x ν)))
          Filter.atTop (𝓝 ((0 : ℂ), (0 : Cn m))) := by
        rw [nhds_prod_eq]
        exact hx00.prodMk hrest_z
      have hcomb := (combine1CLM m).continuous.continuousAt.tendsto.comp hprod'
      simpa [z_seq, Function.comp_def, combine1CLM, combine1_zero_zero] using hcomb
    have hev_in : ∀ᶠ ν in Filter.atTop, z_seq ν ∈ {z : Cn (m + 1) | z ∈ X_tot → z 0 = 0} :=
      hz_tend hZ_le_H₀
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev_ne.and hev_in)
    have hx0_ne : x N 0 ≠ 0 := right_ne_zero_of_mul (by simpa using (hN N (le_refl N)).1)
    have hbz : blowupMap m (z_seq N) = x N := by
      dsimp only [z_seq]
      rw [blowupMap_combine1, smul_smul, mul_inv_cancel₀ hx0_ne, one_smul, combine1_projRest]
    have hz_tot : z_seq N ∈ X_tot := by
      change blowupMap m (z_seq N) ∈ V_rep
      rw [hbz]
      exact hx N
    have hz0 : (z_seq N) 0 = 0 := (hN N (le_refl N)).2 hz_tot
    exact hx0_ne hz0
  obtain ⟨K, hK_mem⟩ := hM_ne
  have hK_ne : K ≠ H₀ := (Finset.mem_erase.mp hK_mem).1
  have hK_fin : K ∈ hfin.toFinset := Finset.mem_of_mem_erase hK_mem
  have hK_comp : K ∈ Z_total.irredComponents := hfin.mem_toFinset.mp hK_fin
  have hK_irr : K.IsIrreducibleAnalyticGerm := hK_comp.1
  let M_other : Finset (SetGerm0 (m + 1)) := hfin.toFinset.erase K
  let A_other : SetGerm0 (m + 1) := M_other.sup id
  have hA_ana : A_other.IsAnalyticGerm := isAnalyticGerm_finset_sup M_other id fun W hW =>
    (hfin.mem_toFinset.mp (Finset.mem_of_mem_erase hW)).1.1
  have hnot_le_A : ¬ (K ≤ A_other) :=
    irredComponents_irredundant hfin.toFinset (fun _ h => hfin.mem_toFinset.mp h) K hK_fin
  have hH₀_le_A : H₀ ≤ A_other := by
    have hmem : H₀ ∈ M_other := Finset.mem_erase.mpr ⟨hK_ne.symm, hH₀_mem⟩
    exact Finset.le_sup (f := id) hmem
  have hK_nle_H₀ : ¬ K ≤ SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} := fun hle =>
    hnot_le_A (hle.trans (hH₀_eq_set ▸ hH₀_le_A))
  obtain ⟨U_K, K_rep, h0U_K, ha_K, hK_eq⟩ := hK_irr.1
  obtain ⟨U_A, A_rep, h0U_A, ha_A, hA_eq⟩ := hA_ana
  have hZ_eq_sup : Z_total = K ⊔ A_other := by
    rw [hsup, ← Finset.insert_erase hK_fin, Finset.sup_insert]
    rfl
  have hX_tot_eq : (SetGerm.ofSet X_tot : SetGerm0 (m + 1)) = SetGerm.ofSet (K_rep ∪ A_rep) := by
    change Z_total = SetGerm.ofSet K_rep ⊔ SetGerm.ofSet A_rep
    rw [hK_eq, hA_eq, hZ_eq_sup]
  rw [SetGerm.ofSet_eq_iff_nhd] at hX_tot_eq
  obtain ⟨U_eq, hU_eqo, h0U_eq, hX_nhd⟩ := hX_tot_eq
  have hH₀_nhd : (SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} : SetGerm0 (m + 1)) ≤ SetGerm.ofSet A_rep := by
    rw [hA_eq, ← hH₀_eq_set]; exact hH₀_le_A
  rw [SetGerm.ofSet_le_iff] at hH₀_nhd
  obtain ⟨U_H, hH₀_sub_A, hU_Ho, h0U_H⟩ := mem_nhds_iff.mp hH₀_nhd
  obtain ⟨_, hK_dense⟩ := isComplexManifoldAt_dense_of_isIrreducible hK_irr
  obtain ⟨U_Ksm, hU_Ksmo, h0U_Ksm, hK_sm_dense⟩ := hK_dense K_rep hK_eq
  obtain ⟨_, hV_dense⟩ := isComplexManifoldAt_dense_of_isIrreducible hV
  obtain ⟨U_Vsm, hU_Vsmo, h0U_Vsm, hV_sm_dense⟩ := hV_dense V_rep hV_rep_eq
  have hK_dim : K.dimWithBot = (q : WithBot ℕ) := by
    have hK_ne_bot : K.dimWithBot ≠ ⊥ := (isComplexManifoldAt_dense_of_isIrreducible hK_irr).1
    have hV_ne_bot : V.dimWithBot ≠ ⊥ := by rw [hdim]; simp
    let U₁ : Set (Cn (m + 1)) :=
      U_K ∩ U_A ∩ U_eq ∩ U_H ∩ (blowupMap m ⁻¹' U_Vsm)
    have hU₁o : IsOpen U₁ :=
      (((ha_K.1.inter ha_A.1).inter hU_eqo).inter hU_Ho).inter
        (hU_Vsmo.preimage (continuous_blowupMap m))
    have h0U₁ : (0 : Cn (m + 1)) ∈ U₁ :=
      ⟨⟨⟨⟨h0U_K, h0U_A⟩, h0U_eq⟩, h0U_H⟩, by simpa [blowupMap_zero] using h0U_Vsm⟩
    let U_sm_all : Set (Cn (m + 1)) := U₁ ∩ U_Ksm
    have hU_sm_allo : IsOpen U_sm_all := hU₁o.inter hU_Ksmo
    have h0U_sm_all : (0 : Cn (m + 1)) ∈ U_sm_all := ⟨h0U₁, h0U_Ksm⟩
    let U_open : Set (Cn (m + 1)) := U_sm_all ∩ (closure A_rep)ᶜ
    have hU_open_o : IsOpen U_open := hU_sm_allo.inter isClosed_closure.isOpen_compl
    have hU_open_eq : U_open = U_sm_all \ A_rep := by
      ext z
      simp only [U_open, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff, and_congr_right_iff]
      intro hzU
      have hzUA : z ∈ U_A := hzU.1.1.1.1.2
      rw [not_iff_not]
      constructor
      · intro hcl
        have hz_int : z ∈ closure A_rep ∩ U_A := ⟨hcl, hzUA⟩
        rwa [isAnalyticSet_closure_inter ha_A] at hz_int
      · exact fun hzA => subset_closure hzA
    have h_ne : (K_rep ∩ U_open).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      apply hnot_le_A
      rw [← hK_eq, ← hA_eq, SetGerm.ofSet_le_iff]
      refine Filter.eventually_of_mem (hU_sm_allo.mem_nhds h0U_sm_all) fun z hzU hzK => ?_
      by_contra hzA
      have hz_in : z ∈ K_rep ∩ U_open := ⟨hzK, by rw [hU_open_eq]; exact ⟨hzU, hzA⟩⟩
      rw [hemp] at hz_in
      exact hz_in
    obtain ⟨u_star, hu_star_K, hu_star_open⟩ := h_ne
    have hu_star_cl : u_star ∈ closure {u ∈ K_rep ∩ U_sm_all | IsComplexManifoldAt K.dim K_rep u} :=
      hK_sm_dense U_sm_all hU_sm_allo h0U_sm_all (fun _ hu => hu.2)
        ⟨hu_star_K, hu_star_open.1⟩
    obtain ⟨p, hp_open, ⟨_, _⟩, hp_man⟩ :=
      mem_closure_iff.mp hu_star_cl U_open hU_open_o hu_star_open
    have hp_sdiff : p ∈ U_sm_all \ A_rep := hU_open_eq ▸ hp_open
    have hp_notA : p ∉ A_rep := hp_sdiff.2
    have hp_U1 : p ∈ U₁ := hp_sdiff.1.1
    have hp_ne0 : p 0 ≠ 0 := fun hp0 => hp_notA (hH₀_sub_A hp_U1.1.2 hp0)
    let U_nz : Set (Cn (m + 1)) := {z : Cn (m + 1) | z 0 ≠ 0}
    let V_nz : Set (Cn (m + 1)) := {x : Cn (m + 1) | x 0 ≠ 0}
    let U_bih : Set (Cn (m + 1)) := U_open ∩ U_nz
    have hU_bih_o : IsOpen U_bih :=
      hU_open_o.inter (isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).continuous)
    have hV_nz_o : IsOpen V_nz :=
      isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).continuous
    let τ : Cn (m + 1) → Cn (m + 1) := fun x => combine1 (x 0) ((x 0)⁻¹ • projRest 1 x)
    have hτ_diff : DifferentiableOn ℂ τ V_nz := by
      have h0 : DifferentiableOn ℂ (fun x : Cn (m + 1) => x 0) V_nz :=
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin (m + 1))).differentiable.differentiableOn
      have hinv : DifferentiableOn ℂ (fun x : Cn (m + 1) => (x 0)⁻¹) V_nz :=
        h0.inv fun _ hx => hx
      have hr : DifferentiableOn ℂ (projRest 1 (n := m + 1)) V_nz :=
        (projRest 1 (n := m + 1)).differentiable.differentiableOn
      exact (combine1CLM m).differentiable.comp_differentiableOn (h0.prodMk (hinv.smul hr))
    have hKV_bih : ∀ z ∈ U_bih, z ∈ K_rep ↔ blowupMap m z ∈ V_rep := fun z hz => by
      have hz_sdiff : z ∈ U_sm_all \ A_rep := hU_open_eq ▸ hz.1
      have hz_Ueq : z ∈ U_eq := hz_sdiff.1.1.1.1.2
      have hz_notA : z ∉ A_rep := hz_sdiff.2
      have hiff := Set.ext_iff.mp hX_nhd z
      simp only [Set.mem_inter_iff, Set.mem_union] at hiff
      exact ⟨fun hzK => (hiff.mpr ⟨Or.inl hzK, hz_Ueq⟩).1,
        fun hzV => (hiff.mp ⟨hzV, hz_Ueq⟩).1.resolve_right hz_notA⟩
    have hσ_man : IsComplexManifoldAt K.dim V_rep (blowupMap m p) :=
      isComplexManifoldAt_of_localBiholo (blowupMap m) τ hU_bih_o hV_nz_o
        (differentiable_blowupMap m).differentiableOn hτ_diff
        (fun z hz => hz.2)
        (fun z hz => by
          dsimp only [τ]
          change combine1 ((blowupMap m z) 0) (((blowupMap m z) 0)⁻¹ • projRest 1 (blowupMap m z)) = z
          have hb0 : (blowupMap m z) 0 = z 0 := rfl
          have hbr : projRest 1 (blowupMap m z) = z 0 • projRest 1 z := by
            apply Cn.ext; intro j
            change (blowupMap m z) ⟨1 + j.val, by omega⟩ = z 0 * z ⟨1 + j.val, by omega⟩
            have hj : (⟨1 + j.val, by omega⟩ : Fin (m + 1)) = j.succ :=
              Fin.ext (by simp [Nat.add_comm])
            rw [hj]
            rfl
          rw [hb0, hbr, smul_smul, inv_mul_cancel₀ hz.2, one_smul, combine1_projRest])
        (fun x hx => by
          dsimp only [τ]
          rw [blowupMap_combine1, smul_smul, mul_inv_cancel₀ hx, one_smul, combine1_projRest])
        hKV_bih ⟨hp_open, hp_ne0⟩ hp_man
    obtain ⟨hσp_V, W_m, O_m, φ_m, ψ_m, hW_mo, hσp_Wm, hO_mo, hφ_m, hψ_m, himg_m, hleft_m⟩ := hσ_man
    have hσp_Usm : blowupMap m p ∈ V_rep ∩ U_Vsm := ⟨hσp_V, hp_U1.2⟩
    have hcl_V := hV_sm_dense U_Vsm hU_Vsmo h0U_Vsm Set.Subset.rfl hσp_Usm
    obtain ⟨y, hy_Wm, ⟨hy_V, _⟩, hy_Vman⟩ := mem_closure_iff.mp hcl_V W_m hW_mo hσp_Wm
    have hy_Kman : IsComplexManifoldAt K.dim V_rep y :=
      ⟨hy_V, W_m, O_m, φ_m, ψ_m, hW_mo, hy_Wm, hO_mo, hφ_m, hψ_m, himg_m, hleft_m⟩
    have hK_eq_V : K.dim = V.dim := IsComplexManifoldAt.unique_dim hy_Kman hy_Vman
    rw [dimWithBot_eq_coe_dim_of_ne_bot hK_ne_bot, hK_eq_V,
      ← dimWithBot_eq_coe_dim_of_ne_bot hV_ne_bot, hdim]
  obtain ⟨U_cl, hU_clo, h0U_cl, hK_cl⟩ :=
    dense_sdiff_zero_coord_of_isIrred hK_irr hK_nle_H₀ hK_eq
  have hK_le_Z : K ≤ Z_total := hK_comp.2.1
  rw [← hK_eq] at hK_le_Z
  change SetGerm.ofSet K_rep ≤ SetGerm.ofSet X_tot at hK_le_Z
  rw [SetGerm.ofSet_le_iff] at hK_le_Z
  obtain ⟨U_KZ, hKZ_sub, hU_KZo, h0U_KZ⟩ := mem_nhds_iff.mp hK_le_Z
  refine ⟨K, hK_irr, hK_dim, ?_⟩
  rw [← hK_eq]
  change SetGerm.ofSet K_rep ⊓ SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} ≤ _
  rw [← SetGerm.ofSet_inter, SetGerm.ofSet_le_iff]
  refine Filter.eventually_of_mem ((hU_clo.inter hU_KZo).mem_nhds ⟨h0U_cl, h0U_KZ⟩) ?_
  rintro z ⟨hzU_cl, hzU_KZ⟩ ⟨hzK, hz0⟩
  refine ⟨hz0, ?_⟩
  change combine1 1 (projRest 1 z) ∈ C87.W6.tangentCone V
  rw [← hV_rep_eq]
  change combine1 1 (projRest 1 z) ∈ tangentConeSet V_rep
  have hz_cl : z ∈ closure {w ∈ K_rep ∩ U_cl | w 0 ≠ 0} := hK_cl ⟨hzK, hzU_cl⟩
  obtain ⟨w, hw_mem, hw_tend⟩ := mem_closure_iff_seq_limit.mp hz_cl
  have hev_KZ : ∀ᶠ ν in Filter.atTop, w ν ∈ U_KZ := hw_tend (hU_KZo.mem_nhds hzU_KZ)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev_KZ
  let w' : ℕ → Cn (m + 1) := fun ν => w (ν + N)
  have hw'_tend : Filter.Tendsto w' Filter.atTop (𝓝 z) :=
    hw_tend.comp (Filter.tendsto_add_atTop_nat N)
  refine ⟨fun ν => blowupMap m (w' ν), fun ν => (w' ν 0)⁻¹, ?_, ?_, ?_⟩
  · intro ν
    exact hKZ_sub (hN (ν + N) (Nat.le_add_left N ν)) (hw_mem (ν + N)).1.1
  · have hb_z : blowupMap m z = 0 := by
      apply Cn.ext; intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact hz0
      · change z 0 * z j.succ = 0
        rw [hz0, zero_mul]
    rw [← hb_z]
    exact ((continuous_blowupMap m).continuousAt.tendsto).comp hw'_tend
  · have heq : (fun ν => (w' ν 0)⁻¹ • blowupMap m (w' ν)) =
        fun ν => combine1 1 (projRest 1 (w' ν)) := funext fun ν => by
      have hw0_ne : w' ν 0 ≠ 0 := (hw_mem (ν + N)).2
      apply Cn.ext; intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · change (w' ν 0)⁻¹ * (w' ν 0) = 1
        exact inv_mul_cancel₀ hw0_ne
      · change (w' ν 0)⁻¹ * (w' ν 0 * w' ν j.succ) = w' ν ⟨1 + j.val, by omega⟩
        rw [← mul_assoc, inv_mul_cancel₀ hw0_ne, one_mul]
        have hj : (⟨1 + j.val, by omega⟩ : Fin (m + 1)) = j.succ := Fin.ext (by simp [Nat.add_comm])
        rw [hj]
    rw [heq]
    have hrest : Filter.Tendsto (fun ν => projRest 1 (w' ν)) Filter.atTop (𝓝 (projRest 1 z)) :=
      ((projRest 1 (n := m + 1)).continuous.continuousAt.tendsto).comp hw'_tend
    have hcomb_cont : Continuous (fun y : Cn m => combine1 (1 : ℂ) y) :=
      (combine1CLM m).continuous.comp (continuous_const.prodMk continuous_id)
    exact (hcomb_cont.continuousAt.tendsto).comp hrest

theorem tangentCone_isPureAlgSet_of_isIrreducible {n q : ℕ} {V : SetGerm0 n}
    (hV : V.IsIrreducibleAnalyticGerm) (hdim : V.dimWithBot = (q : WithBot ℕ)) :
    IsPureAlgSet q (C87.W6.tangentCone V) := by
  classical
  have hqn : q ≤ n := by
    have hne : V.dimWithBot ≠ ⊥ := by rw [hdim]; simp
    have hhas : V.HasDimNear V.dim := hasDimNear_dim_of_ne_bot hne
    have hcoe : V.dimWithBot = (V.dim : WithBot ℕ) := dimWithBot_eq_coe_dim_of_ne_bot hne
    have hVeq : V.dim = q := WithBot.coe_eq_coe.mp (hcoe.symm.trans hdim)
    rw [← hVeq]
    exact hhas.le_ambient
  by_cases hq0 : q = 0
  · subst hq0
    have hsing := idealZeroGerm_eq_singleton_zero_of_irred_dim_zero hV hdim
    rw [hsing]
    exact (tangentCone_singleton_zero_facts n).1
  by_cases hqn_eq : q = n
  · subst hqn_eq
    have hvar : V.IsVarietyGerm q := ⟨hV.1, hdim⟩
    have htop : V = ⊤ := (SetGerm.isVarietyGerm_self_iff_eq_top V).mp hvar
    have htop_sub : V = SetGerm.ofSet ((⊤ : Submodule ℂ (Cn q)) : Set (Cn q)) := by
      rw [htop]; rfl
    rw [htop_sub]
    have hsub := (tangentCone_submodule_facts (⊤ : Submodule ℂ (Cn q))).1
    have hfin : Module.finrank ℂ (⊤ : Submodule ℂ (Cn q)) = q := by
      rw [finrank_top]; simp [Cn]
    rwa [hfin] at hsub
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero hq0
  have hqn_lt : q < n := lt_of_le_of_ne hqn hqn_eq
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  by_contra hnot_pure
  let X : Set (Cn (m + 1)) := C87.W6.tangentCone V
  have hX_hom : IsHomogAlgSet X := tangentCone_isHomogAlgSet hV.1
  have h0X : (0 : Cn (m + 1)) ∈ X := zero_mem_tangentCone_of_memBase (hV.1.memBase_of_ne_bot hV.2.1)
  have hX_dim : (SetGerm.ofSet X : SetGerm0 (m + 1)).dimWithBot = (q : WithBot ℕ) :=
    (tangentCone_dim_eq_of_isIrreducible hV).trans hdim
  have hex_w : ∃ w₀ ∈ X, ¬ (SetGerm.ofSet X : SetGerm (m + 1) w₀).IsPureVarietyGerm q := by
    by_contra hall
    push Not at hall
    exact hnot_pure ⟨hX_hom, ⟨0, h0X⟩, hall⟩
  obtain ⟨w₀, hw₀X, hw₀_not⟩ := hex_w
  obtain ⟨d, w₁, hd1, hdq, hw₁X, hw₁_ne, hw₁_man⟩ :=
    exists_manifold_pt_of_cone_not_pure hX_hom hX_dim hq1 hw₀X hw₀_not
  have hq2 : 2 ≤ q := by omega
  obtain ⟨A₁, hA₁⟩ := cle_map_eq_e0 hw₁_ne
  let V₁ : SetGerm0 (m + 1) := SetGerm.mapCLE A₁ V
  have hV₁_irr : V₁.IsIrreducibleAnalyticGerm := (isIrreducibleAnalyticGerm_mapCLE_iff A₁ V).mpr hV
  have hV₁_dim : V₁.dimWithBot = (q : WithBot ℕ) := by
    rw [dimWithBot_mapCLE A₁ V, hdim]
  let X₁ : Set (Cn (m + 1)) := C87.W6.tangentCone V₁
  have hX₁_eq : X₁ = A₁ '' X := tangentCone_mapCLE A₁ V
  have hX₁_hom : IsHomogAlgSet X₁ := tangentCone_isHomogAlgSet hV₁_irr.1
  have he0X₁ : Cn.e 0 ∈ X₁ := by
    rw [hX₁_eq, ← hA₁]
    exact ⟨w₁, hw₁X, rfl⟩
  have he0_man : IsComplexManifoldAt d X₁ (Cn.e 0) := by
    rw [hX₁_eq, ← hA₁]
    exact isComplexManifoldAt_of_localBiholo (A₁ : Cn (m + 1) → Cn (m + 1)) A₁.symm
      isOpen_univ isOpen_univ A₁.differentiable.differentiableOn A₁.symm.differentiable.differentiableOn
      (Set.mapsTo_univ _ _) (fun z _ => A₁.symm_apply_apply z) (fun x _ => A₁.apply_symm_apply x)
      (fun z _ => A₁.injective.mem_set_image.symm) (Set.mem_univ w₁) hw₁_man
  let Slice : Set (Cn m) := {y : Cn m | combine1 1 y ∈ X₁}
  have hSlice_man : IsComplexManifoldAt (d - 1) Slice 0 :=
    slice_isComplexManifoldAt_of_cone hd1 (fun c _ z hz => hX₁_hom.smul_mem c hz) he0_man
  have hd1_le : d - 1 ≤ m := by omega
  obtain ⟨B, W_s, hW_so, h0W_s, hB_zero⟩ :=
    exists_cle_slice_inter_coord_eq_zero hd1 hd1_le hSlice_man
  obtain ⟨K, hK_irr, hK_dim, hK_blow⟩ :=
    strictBlowup_of_irred_mem_e0 hq1 hqn_lt hV₁_irr hV₁_dim he0X₁
  let B_lin : Cn (m + 1) →ₗ[ℂ] Cn (m + 1) :=
    { toFun := fun z => combine1 (z 0) (B (projRest 1 z))
      map_add' := fun x y => by
        apply Cn.ext; intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · rfl
        · change (B (projRest 1 (x + y))) j = (B (projRest 1 x)) j + (B (projRest 1 y)) j
          rw [map_add, map_add]; rfl
      map_smul' := fun c x => by
        apply Cn.ext; intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · rfl
        · change (B (projRest 1 (c • x))) j = c * (B (projRest 1 x)) j
          rw [map_smul, map_smul]; rfl }
  let B_inv : Cn (m + 1) →ₗ[ℂ] Cn (m + 1) :=
    { toFun := fun z => combine1 (z 0) (B.symm (projRest 1 z))
      map_add' := fun x y => by
        apply Cn.ext; intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · rfl
        · change (B.symm (projRest 1 (x + y))) j = (B.symm (projRest 1 x)) j + (B.symm (projRest 1 y)) j
          rw [map_add, map_add]; rfl
      map_smul' := fun c x => by
        apply Cn.ext; intro k
        refine Fin.cases ?_ (fun j => ?_) k
        · rfl
        · change (B.symm (projRest 1 (c • x))) j = c * (B.symm (projRest 1 x)) j
          rw [map_smul, map_smul]; rfl }
  have hBl : B_inv.comp B_lin = LinearMap.id := by
    ext z k
    change (combine1 ((combine1 (z 0) (B (projRest 1 z))) 0)
      (B.symm (projRest 1 (combine1 (z 0) (B (projRest 1 z)))))) k = z k
    rw [combine1_zero_coord, projRest_one_combine1, B.symm_apply_apply, combine1_projRest]
  have hBr : B_lin.comp B_inv = LinearMap.id := by
    ext z k
    change (combine1 ((combine1 (z 0) (B.symm (projRest 1 z))) 0)
      (B (projRest 1 (combine1 (z 0) (B.symm (projRest 1 z)))))) k = z k
    rw [combine1_zero_coord, projRest_one_combine1, B.apply_symm_apply, combine1_projRest]
  let B_lift : Cn (m + 1) ≃L[ℂ] Cn (m + 1) :=
    (LinearEquiv.ofLinearMap B_lin B_inv hBr hBl).toContinuousLinearEquiv
  have hB_lift_0 : ∀ z : Cn (m + 1), (B_lift z) 0 = z 0 := fun _ => rfl
  have hB_lift_symm_0 : ∀ z : Cn (m + 1), (B_lift.symm z) 0 = z 0 := fun _ => rfl
  have hB_lift_rest : ∀ z : Cn (m + 1), projRest 1 (B_lift z) = B (projRest 1 z) := fun z =>
    projRest_one_combine1 (z 0) (B (projRest 1 z))
  have hB_lift_symm_rest : ∀ z : Cn (m + 1), projRest 1 (B_lift.symm z) = B.symm (projRest 1 z) :=
    fun z => projRest_one_combine1 (z 0) (B.symm (projRest 1 z))
  let K' : SetGerm0 (m + 1) := SetGerm.mapCLE B_lift K
  have hK'_irr : K'.IsIrreducibleAnalyticGerm := (isIrreducibleAnalyticGerm_mapCLE_iff B_lift K).mpr hK_irr
  have hK'_dim : K'.dimWithBot = (q : WithBot ℕ) := by
    rw [dimWithBot_mapCLE B_lift K, hK_dim]
  have hK'_pure : K'.IsPureVarietyGerm q := by
    refine ⟨⟨hK'_irr.1, hK'_dim⟩, fun W hW => ?_⟩
    have hWK : W = K' := hW.2.2 K' hK'_irr hW.2.1 le_rfl
    rwa [hWK]
  obtain ⟨_, K_rep, _, _, hK_eq⟩ := hK_irr.1
  let K'_rep : Set (Cn (m + 1)) := B_lift '' K_rep
  have hK'_rep_eq : SetGerm.ofSet K'_rep = K' := by
    dsimp only [K'_rep, K']
    rw [← hK_eq, SetGerm.mapCLE_ofSet]
  have h0K'_rep : (0 : Cn (m + 1)) ∈ K'_rep := by
    have hm : (SetGerm.ofSet K'_rep : SetGerm0 (m + 1)).MemBase := by
      rw [hK'_rep_eq]
      exact hK'_irr.1.memBase_of_ne_bot hK'_irr.2.1
    rwa [SetGerm.memBase_ofSet] at hm
  have hK_sl_nhd : ∀ᶠ u in 𝓝 (0 : Cn (m + 1)),
      u ∈ K_rep → u 0 = 0 → projRest 1 u ∈ Slice := by
    rw [← hK_eq] at hK_blow
    change SetGerm.ofSet K_rep ⊓ SetGerm.ofSet {z : Cn (m + 1) | z 0 = 0} ≤ _ at hK_blow
    rw [← SetGerm.ofSet_inter, SetGerm.ofSet_le_iff] at hK_blow
    exact hK_blow.mono fun u hu huK hu0 => (hu ⟨huK, hu0⟩).2
  obtain ⟨W_sl, hW_sl_sub, hW_sl_o, h0W_sl⟩ := mem_nhds_iff.mp hK_sl_nhd
  let W'_sl : Set (Cn (m + 1)) := B_lift.symm ⁻¹' W_sl
  have hW'_sl_o : IsOpen W'_sl := hW_sl_o.preimage B_lift.symm.continuous
  have h0W'_sl : (0 : Cn (m + 1)) ∈ W'_sl := by simpa [W'_sl] using h0W_sl
  have hK'_sl : ∀ z ∈ W'_sl, z ∈ K'_rep → z 0 = 0 → projRest 1 z ∈ B '' Slice := by
    intro z hzW hzK' hz0
    obtain ⟨u, huK, hu_eq⟩ := hzK'
    have hu_val : B_lift.symm z = u := by rw [← hu_eq, B_lift.symm_apply_apply]
    have huW : u ∈ W_sl := hu_val ▸ hzW
    have hu0 : u 0 = 0 := by rw [← hu_val, hB_lift_symm_0, hz0]
    have hu_slice : projRest 1 u ∈ Slice := hW_sl_sub huW huK hu0
    have hrest : projRest 1 z = B (projRest 1 u) := by
      rw [← hu_eq, hB_lift_rest]
    rw [hrest]
    exact ⟨projRest 1 u, hu_slice, rfl⟩
  let W₀ : Set (Cn (m + 1)) := W'_sl ∩ ((projRest 1 (n := m + 1)) ⁻¹' W_s)
  have hW₀o : IsOpen W₀ := hW'_sl_o.inter (hW_so.preimage (projRest 1 (n := m + 1)).continuous)
  have h0W₀ : (0 : Cn (m + 1)) ∈ W₀ := ⟨h0W'_sl, by simpa using h0W_s⟩
  have hIso : K' ⊓ SetGerm.ofSet (coordKernelLq (m + 1) q : Set (Cn (m + 1))) =
      SetGerm.ofSet {(0 : Cn (m + 1))} := by
    rw [← hK'_rep_eq, ← SetGerm.ofSet_inter, SetGerm.ofSet_eq_iff]
    refine Filter.eventually_of_mem (hW₀o.mem_nhds h0W₀) fun z hzW₀ => propext ?_
    constructor
    · rintro ⟨hzK', hzL⟩
      rw [SetLike.mem_coe, mem_coordKernelLq_iff] at hzL
      have hz0 : z 0 = 0 := hzL 0 (show (0 : Fin (m + 1)).val < q by simpa using Nat.succ_le_iff.mp hq1)
      have hslice : projRest 1 z ∈ B '' Slice := hK'_sl z hzW₀.1 hzK' hz0
      have hy0 : ∀ i : Fin (d - 1), (projRest 1 z) ⟨i.val, by omega⟩ = 0 := fun i => by
        have hlt : 1 + i.val < m + 1 := by omega
        change z ⟨1 + i.val, by omega⟩ = 0
        exact hzL ⟨1 + i.val, hlt⟩ (show (⟨1 + i.val, hlt⟩ : Fin (m + 1)).val < q by dsimp only; omega)
      have hrest0 : projRest 1 z = 0 := hB_zero (projRest 1 z) ⟨hslice, hzW₀.2⟩ hy0
      rw [← combine1_projRest z, hz0, hrest0]
      exact combine1_zero_zero
    · rintro rfl
      exact ⟨h0K'_rep, (coordKernelLq (m + 1) q).zero_mem⟩
  obtain ⟨r', r'', repV, μ, d_discr, hr', hr'', hAna_r, _, hrep_eq, hCyl_sub, hμ, hd_holo,
      hd_ne, hProper, hFiber0, hGraphs, _⟩ :=
    analyticCover_core_lt_std hq1 hqn_lt hK'_pure hIso (hW₀o.mem_nhds h0W₀)
  have hrep_sub : repV ⊆ cylinderSet (polydisc r') (polydisc r'') := hAna_r.2.1
  let U' : Set (Cn q) := polydisc r'
  let π_V : repV → U' := fun x => ⟨projFirst q x.1, (hrep_sub x.2).1⟩
  have hProper' : IsProperMap π_V := by
    let e_dom : repV ≃ₜ {z ∈ repV | projFirst q z ∈ polydisc r'} :=
      { toFun := fun x => ⟨x.1, x.2, (hrep_sub x.2).1⟩
        invFun := fun x => ⟨x.1, x.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    exact hProper.comp e_dom.isProperMap
  have hproj_im : projFirst q '' repV = polydisc r' :=
    localGraphs_projFirst_image hqn_lt.le hr' hμ hrep_sub hProper' hd_holo hd_ne hGraphs
  have hrep_eq_K' : (SetGerm.ofSet repV : SetGerm0 (m + 1)) = SetGerm.ofSet K'_rep := by
    rw [hrep_eq, hK'_rep_eq]
  rw [SetGerm.ofSet_eq_iff_nhd] at hrep_eq_K'
  obtain ⟨W_ag, hW_ago, h0W_ag, h_ag⟩ := hrep_eq_K'
  have hU'o : IsOpen U' := isOpen_polydisc r'
  have h0U' : (0 : Cn q) ∈ U' := fun i => by simp [hr' i]
  let C_bad : Set repV := {x : repV | x.1 ∉ W_ag}
  have hC_bad_cl : IsClosed C_bad := (hW_ago.isClosed_compl.preimage continuous_subtype_val)
  have hK_im_cl : IsClosed (π_V '' C_bad) := hProper'.isClosedMap C_bad hC_bad_cl
  have h0_notin : (⟨0, h0U'⟩ : U') ∉ π_V '' C_bad := by
    rintro ⟨x, hxC, hx0⟩
    have hproj0 : projFirst q x.1 = 0 := congrArg Subtype.val hx0
    have hx_sing : x.1 ∈ repV ∩ {z : Cn (m + 1) | projFirst q z = 0} := ⟨x.2, hproj0⟩
    rw [hFiber0] at hx_sing
    have hx0_val : x.1 = 0 := hx_sing
    exact hxC (hx0_val ▸ h0W_ag)
  let O_small : Set (Cn q) := Subtype.val '' ((π_V '' C_bad)ᶜ)
  have hO_small_o : IsOpen O_small :=
    hU'o.isOpenMap_subtype_val _ hK_im_cl.isOpen_compl
  have h0O_small : (0 : Cn q) ∈ O_small := ⟨⟨0, h0U'⟩, h0_notin, rfl⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hO_small_o 0 h0O_small
  let i_last : Fin q := ⟨q - 1, by omega⟩
  let ε : ℝ := min (r' i_last) δ / 2
  have hε_pos : 0 < ε := by
    have hr_pos := hr' i_last
    positivity
  let w' : Cn q := (ε : ℂ) • Cn.e i_last
  have hw'_ball : w' ∈ Metric.ball (0 : Cn q) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
    exact lt_of_lt_of_le (half_lt_self (lt_min (hr' i_last) hδ_pos)) (min_le_right _ _)
  have hw'_O : w' ∈ O_small := hδ_ball hw'_ball
  have hw'_U' : w' ∈ U' := by
    obtain ⟨u, _, hu_eq⟩ := hw'_O
    rw [← hu_eq]
    exact u.2
  have hw'_im : w' ∈ projFirst q '' repV := hproj_im ▸ hw'_U'
  obtain ⟨z, hz_rep, hz_proj⟩ := hw'_im
  have hz_W0 : z ∈ W₀ := hCyl_sub (hrep_sub hz_rep)
  have hz_Wag : z ∈ W_ag := by
    by_contra hz_not
    have hmem : π_V ⟨z, hz_rep⟩ ∈ π_V '' C_bad := ⟨⟨z, hz_rep⟩, hz_not, rfl⟩
    obtain ⟨u, hu_not, hu_eq⟩ := hw'_O
    have hu_eq' : u = π_V ⟨z, hz_rep⟩ := Subtype.ext (hu_eq.trans hz_proj.symm)
    rw [hu_eq'] at hu_not
    exact hu_not hmem
  have hz_K' : z ∈ K'_rep := by
    have hmem : z ∈ repV ∩ W_ag := ⟨hz_rep, hz_Wag⟩
    rw [h_ag] at hmem
    exact hmem.1
  have hz0 : z 0 = 0 := by
    let i0_q : Fin q := ⟨0, by omega⟩
    have h0' : (projFirst q z) i0_q = w' i0_q := by rw [hz_proj]
    have h0_val : (projFirst q z) i0_q = z 0 := by
      change (if h : (0 : ℕ) < m + 1 then z ⟨0, h⟩ else 0) = z 0
      simp
    have hw'0 : w' i0_q = 0 := by
      have hne0 : i0_q ≠ i_last := by
        intro h
        have hv := congrArg Fin.val h
        change 0 = q - 1 at hv
        omega
      simp [w', hne0]
    rw [← h0_val, h0', hw'0]
  have hz_slice : projRest 1 z ∈ B '' Slice := hK'_sl z hz_W0.1 hz_K' hz0
  have hz_first : ∀ i : Fin (d - 1), (projRest 1 z) ⟨i.val, by omega⟩ = 0 := fun i => by
    have hi_q : 1 + i.val < q := by omega
    have h_val : (projRest 1 z) ⟨i.val, by omega⟩ = (projFirst q z) ⟨1 + i.val, hi_q⟩ := by
      change z ⟨1 + i.val, by omega⟩ = (if h' : 1 + i.val < m + 1 then z ⟨1 + i.val, h'⟩ else 0)
      simp only [show 1 + i.val < m + 1 by omega, ↓reduceDIte]
    have hne : (⟨1 + i.val, hi_q⟩ : Fin q) ≠ i_last := by
      intro h
      have hv := congrArg Fin.val h
      change 1 + i.val = q - 1 at hv
      omega
    rw [h_val, hz_proj]
    simp [w', hne]
  have hz_rest0 : projRest 1 z = 0 := hB_zero (projRest 1 z) ⟨hz_slice, hz_W0.2⟩ hz_first
  have hlast_rest : (projRest 1 z) ⟨q - 2, by omega⟩ = (projFirst q z) i_last := by
    have h2 : q - 1 < m + 1 := by omega
    change z ⟨1 + (q - 2), by omega⟩ = (if h' : q - 1 < m + 1 then z ⟨q - 1, h'⟩ else 0)
    simp only [h2, ↓reduceDIte]
    exact congrArg (fun k => z k) (Fin.ext (by dsimp only; omega))
  rw [hz_rest0, PiLp.zero_apply, hz_proj] at hlast_rest
  have hε0 : (ε : ℂ) = 0 := by
    simpa [w'] using hlast_rest.symm
  exact (Complex.ofReal_ne_zero.mpr (ne_of_gt hε_pos)) hε0

theorem isPureAlgSet_finset_union {n q : ℕ} {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    (F : ι → Set (Cn n)) (hF : ∀ i ∈ S, IsPureAlgSet q (F i)) :
    IsPureAlgSet q (⋃ i ∈ S, F i) := by
  classical
  have hX_hom : IsHomogAlgSet (⋃ i ∈ S, F i) := by
    induction S using Finset.induction_on with
    | empty => exact False.elim (Finset.not_nonempty_empty hne)
    | @insert a s has ih =>
      rw [Finset.set_biUnion_insert]
      by_cases hs : s.Nonempty
      · exact (hF a (Finset.mem_insert_self a s)).1.union
          (ih hs (fun i hi => hF i (Finset.mem_insert_of_mem hi)))
      · rw [Finset.not_nonempty_iff_eq_empty] at hs
        subst hs
        simpa using (hF a (Finset.mem_insert_self a ∅)).1
  let X : Set (Cn n) := ⋃ i ∈ S, F i
  have hX_ne : X.Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hne
    obtain ⟨x, hx⟩ := (hF i₀ hi₀).2.1
    exact ⟨x, Set.mem_biUnion hi₀ hx⟩
  refine ⟨hX_hom, hX_ne, fun w hw => ?_⟩
  rw [← isPureVarietyGerm_subBase_iff]
  let S_w : Finset ι := S.filter (fun i => w ∈ F i)
  have hSw_ne : S_w.Nonempty := by
    obtain ⟨i₀, hi₀, hw₀⟩ := Set.mem_iUnion₂.mp hw
    exact ⟨i₀, Finset.mem_filter.mpr ⟨hi₀, hw₀⟩⟩
  let U_out : Set (Cn n) := ⋂ i ∈ S \ S_w, (F i)ᶜ
  have hU_out_o : IsOpen U_out := isOpen_biInter_finset fun i hi =>
    (hF i (Finset.mem_sdiff.mp hi).1).1.isAlgSet.isClosed.isOpen_compl
  have hwU_out : w ∈ U_out := Set.mem_iInter₂.mpr fun i hi hwFi =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1, hwFi⟩)
  have hX_eq_germ : (SetGerm.ofSet X : SetGerm n w) = SetGerm.ofSet (⋃ i ∈ S_w, F i) := by
    rw [SetGerm.ofSet_eq_iff]
    refine Filter.eventually_of_mem (hU_out_o.mem_nhds hwU_out) fun z hzU => propext ?_
    change z ∈ ⋃ i ∈ S, F i ↔ z ∈ ⋃ i ∈ S_w, F i
    rw [Set.mem_iUnion₂, Set.mem_iUnion₂]
    constructor
    · rintro ⟨i, hiS, hzi⟩
      have hiSw : i ∈ S_w := by
        by_contra hnot
        exact (Set.mem_iInter₂.mp hzU i (Finset.mem_sdiff.mpr ⟨hiS, hnot⟩)) hzi
      exact ⟨i, hiSw, hzi⟩
    · rintro ⟨i, hiSw, hzi⟩
      exact ⟨i, (Finset.mem_filter.mp hiSw).1, hzi⟩
  let G : ι → SetGerm0 n := fun i => (SetGerm.ofSet (F i) : SetGerm n w).subBase
  have hG_pure : ∀ i ∈ S_w, (G i).IsPureVarietyGerm q := fun i hi => by
    have hfi := Finset.mem_filter.mp hi
    exact (isPureVarietyGerm_subBase_iff _).mpr ((hF i hfi.1).2.2 w hfi.2)
  have hG_ana : ∀ i ∈ S_w, (G i).IsAnalyticGerm := fun i hi => (hG_pure i hi).1.1
  let V_w : SetGerm0 n := (SetGerm.ofSet X : SetGerm n w).subBase
  have hVw_sup : V_w = S_w.sup G := by
    dsimp only [V_w, G]
    rw [hX_eq_germ, ofSet_biUnion_finset, subBase_finset_sup]
  have hVw_ana : V_w.IsAnalyticGerm := by
    rw [hVw_sup]
    exact isAnalyticGerm_finset_sup S_w G hG_ana
  have hVw_dim : V_w.dimWithBot = (q : WithBot ℕ) := by
    rw [hVw_sup, dimWithBot_finset_sup_of_isAnalyticGerm S_w G hG_ana]
    refine le_antisymm (Finset.sup_le fun i hi => (hG_pure i hi).1.2.le) ?_
    obtain ⟨i₀, hi₀⟩ := hSw_ne
    calc (q : WithBot ℕ) = (G i₀).dimWithBot := (hG_pure i₀ hi₀).1.2.symm
      _ ≤ S_w.sup (fun i => (G i).dimWithBot) := Finset.le_sup (f := fun i => (G i).dimWithBot) hi₀
  refine ⟨⟨hVw_ana, hVw_dim⟩, fun C hC => ?_⟩
  have hC_le : C ≤ S_w.sup G := hVw_sup ▸ hC.2.1
  obtain ⟨i, hiSw, hCG⟩ := irred_le_of_le_finset_sup hC.1 S_w G hG_ana hC_le
  obtain ⟨hfini, hsupi, _, _⟩ := analyticGerms_core_decomp_std (G i) (hG_ana i hiSw)
  have hC_le_sup : C ≤ hfini.toFinset.sup id := hsupi ▸ hCG
  obtain ⟨W, hW, hCW⟩ := irred_le_of_le_finset_sup hC.1 hfini.toFinset id
    (fun W' hW' => (hfini.mem_toFinset.mp hW').1.1) hC_le_sup
  have hW_comp : W ∈ (G i).irredComponents := hfini.mem_toFinset.mp hW
  have hW_le_Vw : W ≤ V_w := by
    rw [hVw_sup]
    exact hW_comp.2.1.trans (Finset.le_sup (f := G) hiSw)
  have hCW_eq : C = W := hC.2.2 W hW_comp.1 hCW hW_le_Vw
  rw [hCW_eq]
  exact (hG_pure i hiSw).2 W hW_comp

/-- Target of `pf-p10-cone-pure`: purity preservation `V.IsPureVarietyGerm q → IsPureAlgSet q (C₀ V)`. -/
theorem tangentCone_pure_of_pure {n q : ℕ} {V : SetGerm0 n} (hq : V.IsPureVarietyGerm q) :
    IsPureAlgSet q (C87.W6.tangentCone V) := by
  classical
  have hV_ana : V.IsAnalyticGerm := hq.1.1
  have hV_ne : V ≠ ⊥ := fun hbot => by
    have hdim := hq.1.2
    rw [hbot, SetGerm.dimWithBot_bot] at hdim
    simp at hdim
  obtain ⟨hfin, hsup, _, _⟩ := analyticGerms_core_decomp_std V hV_ana
  have hfin_ne : hfin.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sup_empty] at hsup
    exact hV_ne hsup
  have hcone_eq : C87.W6.tangentCone V = ⋃ C ∈ hfin.toFinset, C87.W6.tangentCone C := by
    conv_lhs => rw [hsup]
    exact tangentCone_finset_sup_set hfin.toFinset id
  rw [hcone_eq]
  refine isPureAlgSet_finset_union hfin.toFinset hfin_ne (fun C => C87.W6.tangentCone C) ?_
  intro C hC
  have hC_comp : C ∈ V.irredComponents := hfin.mem_toFinset.mp hC
  exact tangentCone_isPureAlgSet_of_isIrreducible hC_comp.1 (hq.2 C hC_comp)

end Catlin.Standard.AnalyticGeometry.Cone.ConePure
